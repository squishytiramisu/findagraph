/**
 * Zero-dependency loader & bridge for `findagraph.wasm` (compiled from Rust `src/wasm.rs`).
 * Exposes the real optimized Rust `adaptive::solve_adaptive` synthesizer, `FormulaConstraint`
 * parser, `graph6` codec, and all 121 registered properties directly in the browser.
 */

const textEncoder = new TextEncoder();
const textDecoder = new TextDecoder('utf-8');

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

export function initWasm(url = './findagraph.wasm') {
  if (wasmExports) return Promise.resolve(true);
  if (loadPromise) return loadPromise;

  loadPromise = (async () => {
    try {
      const imports = {};
      let instance;
      if (typeof WebAssembly.instantiateStreaming === 'function') {
        try {
          const resp = await fetch(url);
          if (!resp.ok) throw new Error(`HTTP ${resp.status} loading ${url}`);
          const res = await WebAssembly.instantiateStreaming(resp, imports);
          instance = res.instance;
        } catch {
          const resp = await fetch(url);
          if (!resp.ok) throw new Error(`HTTP ${resp.status} loading ${url}`);
          const buf = await resp.arrayBuffer();
          const res = await WebAssembly.instantiate(buf, imports);
          instance = res.instance;
        }
      } else {
        const resp = await fetch(url);
        if (!resp.ok) throw new Error(`HTTP ${resp.status} loading ${url}`);
        const buf = await resp.arrayBuffer();
        const res = await WebAssembly.instantiate(buf, imports);
        instance = res.instance;
      }

      const exp = instance.exports;
      if (
        !exp ||
        typeof exp.wasm_alloc !== 'function' ||
        typeof exp.wasm_dealloc !== 'function' ||
        typeof exp.wasm_synthesize !== 'function' ||
        typeof exp.wasm_check_feasibility !== 'function' ||
        typeof exp.wasm_load_graph !== 'function' ||
        typeof exp.wasm_eval_property !== 'function' ||
        typeof exp.wasm_spectrum !== 'function'
      ) {
        throw new Error('WASM module missing expected exports');
      }
      wasmExports = exp;
      loadError = null;
      return true;
    } catch (err) {
      loadError = err instanceof Error ? err.message : String(err);
      wasmExports = null;
      return false;
    }
  })();

  return loadPromise;
}

export function isWasmReady() {
  return wasmExports !== null;
}

export function getWasmError() {
  return loadError;
}

/** Load the graph that later `wasmEvalJob` calls are about. */
export function wasmLoadGraph(graph6) {
  if (!wasmExports) return { ok: false, error: 'WASM engine not loaded' };
  return callWithUtf8(wasmExports, 'wasm_load_graph', graph6);
}

/** Properties whose undefined value stands for infinity (no cycle, or not connected). */
const INFINITE_WHEN_NULL = new Set(['girth', 'kirchhoff_index']);

/**
 * Evaluate a property id, `spectrum:adjacency` (descending) or `spectrum:laplacian` (ascending)
 * on the loaded graph. Returns `{ ok, value }` with the values the JS engine would give.
 */
export function wasmEvalJob(job) {
  if (!wasmExports) return { ok: false, error: 'WASM engine not loaded' };
  if (job.startsWith('spectrum:')) {
    const kind = job.slice('spectrum:'.length);
    const res = callWithUtf8(wasmExports, 'wasm_spectrum', kind);
    if (res.ok) res.value.sort(kind === 'laplacian' ? (a, b) => a - b : (a, b) => b - a);
    return res;
  }
  const res = callWithUtf8(wasmExports, 'wasm_eval_property', job);
  if (res.ok && res.value === null && INFINITE_WHEN_NULL.has(job)) res.value = Infinity;
  return res;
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

export function wasmCheckFeasibility(req) {
  if (!wasmExports) {
    return { ok: false, unsat: false, error: 'WASM engine not loaded' };
  }
  return callWithUtf8(wasmExports, 'wasm_check_feasibility', serializeSynthRequest(req));
}

/**
 * Serialize a synthesis request into newline-delimited `key=value` lines and
 * execute the real Rust `adaptive::solve_adaptive` solver.
 */
export function wasmSynthesize(req) {
  if (!wasmExports) {
    return { ok: false, error: 'WASM engine not loaded' };
  }
  return callWithUtf8(wasmExports, 'wasm_synthesize', serializeSynthRequest(req));
}
