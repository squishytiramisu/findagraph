/**
 * Zero-dependency loader & bridge for `findagraph.wasm` (compiled from Rust `src/wasm.rs` and
 * `src/wasm_kinds.rs`): the searches, the impossibility check, formulas, constructions, and the
 * properties of every kind of graph with their descriptions.
 */

const textEncoder = new TextEncoder();
const textDecoder = new TextDecoder('utf-8');

const REQUIRED_EXPORTS = [
  'wasm_list_parameters',
  'wasm_combination_table',
  'wasm_explain_combination',
  'wasm_alloc',
  'wasm_dealloc',
  'wasm_synthesize',
  'wasm_check_feasibility',
  'wasm_list_properties',
  'wasm_load_graph',
  'wasm_eval_property',
  'wasm_spectrum',
  'wasm_list_vocabulary',
  'wasm_check_formula',
  'wasm_parse_query',
  'wasm_write_query',
  'wasm_eval_formula',
  'wasm_apply_construction',
  'wasm_list_kinds',
  'wasm_default_labels',
  'wasm_load_structure',
  'wasm_view_structure',
  'wasm_find_structure',
];

const NOT_LOADED = Object.freeze({ ok: false, error: 'The engine is not loaded' });

let wasmModule = null;
let wasmExports = null;
let loadPromise = null;
let loadError = null;

function readResultJson(exports) {
  const ptr = exports.wasm_result_ptr();
  const len = exports.wasm_result_len();
  if (!len) return { ok: false, error: 'Empty WASM response' };
  const view = new Uint8Array(exports.memory.buffer, ptr, len);
  const text = textDecoder.decode(view);
  return JSON.parse(text);
}

function callWithUtf8(exports, fnName, inputStr) {
  const bytes = textEncoder.encode(inputStr);
  const ptr = exports.wasm_alloc(bytes.length || 1);
  try {
    const mem = new Uint8Array(exports.memory.buffer);
    mem.set(bytes, ptr);
    const code = exports[fnName](ptr, bytes.length);
    const payload = readResultJson(exports);
    if (!code && payload && payload.ok !== false) {
      payload.ok = false;
    }
    return payload;
  } finally {
    exports.wasm_dealloc(ptr, bytes.length || 1);
  }
}

async function compile(url) {
  const load = async () => {
    const resp = await fetch(url);
    if (!resp.ok) throw new Error(`HTTP ${resp.status} loading ${url}`);
    return resp;
  };
  if (typeof WebAssembly.compileStreaming === 'function') {
    try {
      return await WebAssembly.compileStreaming(load());
    } catch {
      // Streaming needs the right MIME type, which not every server sends.
    }
  }
  return WebAssembly.compile(await (await load()).arrayBuffer());
}

/**
 * Start the engine from its URL, or from a module that `getWasmModule` returned elsewhere.
 * Resolves to whether it started.
 */
export function initWasm(source = './findagraph.wasm') {
  loadPromise ??= (async () => {
    try {
      const module = source instanceof WebAssembly.Module ? source : await compile(source);
      const { exports } = await WebAssembly.instantiate(module, {});
      const missing = REQUIRED_EXPORTS.filter((name) => typeof exports[name] !== 'function');
      if (missing.length > 0) throw new Error(`findagraph.wasm lacks ${missing.join(', ')}`);
      wasmModule = module;
      wasmExports = exports;
      return true;
    } catch (err) {
      loadError = err instanceof Error ? err.message : String(err);
      return false;
    }
  })();
  return loadPromise;
}

/** The compiled engine, which workers can start from without loading it again. */
export function getWasmModule() {
  return wasmModule;
}

export function isWasmReady() {
  return wasmExports !== null;
}

export function getWasmError() {
  return loadError;
}

/**
 * Every property of a kind of graph as `{ id, base, label, kind, group, desc, slow, underlying,
 * args }`, in display order.
 */
export function wasmListProperties(kind = 'simple') {
  return callWithUtf8(wasmExports, 'wasm_list_properties', kind).value;
}

/** `{ functions, aliases, constructions, presets }` for formulas. */
export function wasmListVocabulary() {
  wasmExports.wasm_list_vocabulary();
  return readResultJson(wasmExports);
}

/** The kinds of graphs besides simple ones, with their presets. */
export function wasmListKinds() {
  wasmExports.wasm_list_kinds();
  return readResultJson(wasmExports).value;
}

/** Load the graph that later `wasmEvalJob` calls are about, from `{ graph6 }` or `{ structure }`. */
export function wasmLoadGraph({ graph6, structure }) {
  if (!wasmExports) return NOT_LOADED;
  return structure === undefined
    ? callWithUtf8(wasmExports, 'wasm_load_graph', graph6)
    : callWithUtf8(wasmExports, 'wasm_load_structure', structure);
}

/**
 * Evaluate a property by name, `spectrum:adjacency` (descending) or `spectrum:laplacian`
 * (ascending) on the loaded graph. Returns `{ ok, value }`. The value of an undefined property is
 * null. The strings 'too large', 'overflow' and '-overflow' stand for values that need too much
 * memory, or are past the range of numbers.
 */
export function wasmEvalJob(job) {
  if (!wasmExports) return NOT_LOADED;
  if (job.startsWith('spectrum:')) {
    const kind = job.slice('spectrum:'.length);
    const res = callWithUtf8(wasmExports, 'wasm_spectrum', kind);
    if (res.ok) res.value.sort(kind === 'laplacian' ? (a, b) => a - b : (a, b) => b - a);
    return res;
  }
  const res = callWithUtf8(wasmExports, 'wasm_eval_property', job);
  if (res.ok) res.value = readNumber(res.value);
  return res;
}

/** JSON has no infinite numbers, so the engine sends them as text. */
function readNumber(value) {
  if (value === 'infinity') return Infinity;
  return value === '-infinity' ? -Infinity : value;
}

/**
 * Check a formula about a kind of graph. Returns `{ ok, type, properties, hint, error }`: `type` is
 * 'bool' or 'num', `properties` the canonical names used, and `hint` why a number is no condition.
 */
export function wasmCheckFormula(kind, src) {
  if (!wasmExports) return NOT_LOADED;
  return callWithUtf8(wasmExports, 'wasm_check_formula', `${kind}\n${src}`);
}

/**
 * Evaluate a formula with the property values in `values`, by canonical name. `status` says
 * 'pending', 'slow' or 'failed' for those without a value. Returns `{ ok, type, value, penalty }`
 * or `{ ok: false, unknown, error }`, where `unknown` means that a missing value could decide it.
 */
export function wasmEvalFormula(kind, src, values, status = {}) {
  const check = wasmCheckFormula(kind, src);
  if (!check.ok) return check;
  const lines = check.properties.map((name) => {
    const value = values[name];
    const text = value === Infinity ? 'infinity' : status[name] ?? (value === undefined ? 'pending' : String(value));
    return `${name}=${text}`;
  });
  const input = [kind, src.replace(/\s+/g, ' '), ...lines].join('\n');
  const res = callWithUtf8(wasmExports, 'wasm_eval_formula', input);
  if (res.ok) res.value = readNumber(res.value);
  return res;
}

/** Apply a construction such as `line`. Returns `{ ok, graph6 }`. */
export function wasmApplyConstruction(name, graph6) {
  if (!wasmExports) return NOT_LOADED;
  return callWithUtf8(wasmExports, 'wasm_apply_construction', `${name}\n${graph6}`);
}

/** Labels that a search uses unless told otherwise, as `{ ok, value: [least, most] }`. */
export function wasmDefaultLabels(kind, n) {
  if (!wasmExports) return NOT_LOADED;
  return callWithUtf8(wasmExports, 'wasm_default_labels', `${kind}\n${n}`);
}

/** Read the text form of a graph and place it: `{ ok, structure }`, as in `src/wasm_kinds.rs`. */
export function wasmViewStructure(text) {
  if (!wasmExports) return NOT_LOADED;
  return callWithUtf8(wasmExports, 'wasm_view_structure', text);
}

/** Search for a graph of any kind. `req` holds the keys listed at `wasm_find_structure`. */
export function wasmFindStructure(req) {
  if (!wasmExports) return NOT_LOADED;
  const lines = Object.entries(req).map(([key, value]) => `${key}=${String(value).trim().replace(/\s+/g, ' ')}`);
  return callWithUtf8(wasmExports, 'wasm_find_structure', lines.join('\n'));
}

function serializeSynthRequest(req) {
  const lines = [];
  const push = (k, v) => {
    if (v !== undefined && v !== null && v !== '') {
      lines.push(`${k}=${v}`);
    }
  };

  push('n', req.n);
  if (req.regular !== null && req.regular !== undefined) push('regular', req.regular);
  if (req.m !== null && req.m !== undefined) push('m', req.m);
  push('connected', req.connected ? 1 : 0);
  push('bridgeless', req.bridgeless ? 1 : 0);
  push('triangle_free', req.triangle_free ? 1 : 0);
  push('bipartite', req.bipartite ? 1 : 0);
  if (req.girth_min !== null && req.girth_min !== undefined) push('girth_min', req.girth_min);
  if (req.diameter_max !== null && req.diameter_max !== undefined) push('diameter_max', req.diameter_max);
  if (req.diameter_eq !== null && req.diameter_eq !== undefined) push('diameter_eq', req.diameter_eq);
  if (req.min_deg !== null && req.min_deg !== undefined) push('min_deg', req.min_deg);
  if (req.max_deg !== null && req.max_deg !== undefined) push('max_deg', req.max_deg);
  push('max_iters', req.max_iters || 6000);
  push('restarts', req.restarts || 3);
  push('seed', req.seed ?? 42);

  if (Array.isArray(req.formulas)) {
    for (const f of req.formulas) {
      if (f && String(f).trim()) {
        // The request is line-based, and a formula may span several lines.
        lines.push(`formula=${String(f).trim().replace(/\s+/g, ' ')}`);
      }
    }
  }

  return lines.join('\n');
}

/**
 * Read a query such as `n=10, connected, girth>=5`. Returns `{ ok, controls, constraints, formulas }`
 * or `{ ok: false, error }`; `src/wasm.rs` describes the parts.
 */
export function wasmParseQuery(text) {
  if (!wasmExports) return NOT_LOADED;
  return callWithUtf8(wasmExports, 'wasm_parse_query', text);
}

/** The query that says the same as a synthesis request. */
export function wasmWriteQuery(req) {
  return callWithUtf8(wasmExports, 'wasm_write_query', serializeSynthRequest(req)).value;
}

export function wasmCheckFeasibility(req) {
  if (!wasmExports) {
    return { ok: false, unsat: false, error: 'WASM engine not loaded' };
  }
  return callWithUtf8(wasmExports, 'wasm_check_feasibility', serializeSynthRequest(req));
}

/**
 * Serialize a synthesis request into newline-delimited `key=value` lines and
 * run the search in Rust, `portfolio::find`.
 */
export function wasmSynthesize(req) {
  if (!wasmExports) {
    return { ok: false, error: 'WASM engine not loaded' };
  }
  return callWithUtf8(wasmExports, 'wasm_synthesize', serializeSynthRequest(req));
}

/** The searches that `synth_worker.js` can run. */
export const SEARCHES = Object.freeze({ simple: wasmSynthesize, kinds: wasmFindStructure });

/** The parameters of the Combinations view as `{ symbol, label }`. */
export function wasmListParameters() {
  wasmExports.wasm_list_parameters();
  return readResultJson(wasmExports).value;
}

/** Decide each cell of a table: `{ ok, about, rows }`, with `x`, `o` or `?` for each cell. */
export function wasmCombinationTable({ row, column, largest, fixed }) {
  return callWithUtf8(wasmExports, 'wasm_combination_table', [row, column, largest, fixed].join('\n'));
}

/** Explain the decision for values such as `n=9, ω=3`: `{ ok, text, graph6, query }`. */
export function wasmExplainCombination(values) {
  return callWithUtf8(wasmExports, 'wasm_explain_combination', values);
}
