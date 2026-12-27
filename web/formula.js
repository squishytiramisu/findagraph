/**
 * Safe, zero-dependency, zero-eval() recursive-descent formula parser & evaluator
 * for arbitrary arithmetic and boolean expressions over all findagraph properties.
 *
 * Pure ES module accepting the same language as `src/formula.rs`:
 * - Literals: ints, floats, scientific notation, `true`, `false`, identifiers & aliases
 * - Unary: `-`, `+`, `!`, `not`
 * - Power: `^` (right-associative, binds tighter than unary `-`: `-2^2 === -4`, `2^-3 === 0.125`)
 * - Multiplicative: `*`, `/`, `%`
 * - Additive: `+`, `-`
 * - Comparison: `==`, `=`, `!=`, `<`, `<=`, `>`, `>=`
 * - Boolean: `&&`, `and`, `||`, `or`
 * - Built-in functions: `abs`, `min`, `max`, `sqrt`, `floor`, `ceil`, `round`, `log`, `ln`, `pow`
 *
 * Exports:
 * - `parseFormula(src)` -> `{ ok, ast, variables, error? }`
 * - `checkFormula(ast, kindOf)` -> `{ ok, type: 'bool'|'num', error? }`, independent of any graph
 * - `evalFormula(astOrSrc, valuesMap)` -> `{ ok, value, penalty, type: 'bool'|'num', error? }`
 * - `FORMULA_PRESETS`: 16 mathematical conjecture/query presets using exact registered IDs
 * - `FORMULA_ALIASES`: shorthand alias -> registered property ID mapping
 */

const EPS = 1e-9;
const MISSING_PENALTY = 1e6;

/** Properties whose value is infinite, rather than undefined, on some graphs. */
const INFINITE_PROPERTIES = new Set([
  'girth',
  'odd_girth',
  'kirchhoff_index',
  'num_spanning_trees', // past 1.79e308
  'automorphism_group_order', // past 1.79e308
]);

/** Shorthand identifier aliases mapped to canonical registered property IDs. */
export const FORMULA_ALIASES = Object.freeze({
  n: 'order',
  m: 'size',
  g: 'girth',
  d: 'diameter',
  delta: 'min_degree',
  Delta: 'max_degree',
  k: 'vertex_connectivity',
  diam: 'diameter',
  rad: 'radius',
  chi: 'chromatic_number',
  omega: 'clique_number',
  alpha: 'independence_number',
  num_vertices: 'order',
  num_edges: 'size',
  energy: 'graph_energy',
  lambda2: 'algebraic_connectivity',
  wiener: 'wiener_index',
  connected: 'is_connected',
  bipartite: 'is_bipartite',
  bridgeless: 'is_bridgeless',
  regular: 'is_regular',
  cubic: 'is_cubic',
  planar: 'is_planar',
  hamiltonian: 'is_hamiltonian',
  triangle_free: 'is_triangle_free',
  triangles: 'num_triangles',
  bridges: 'num_bridges',
});

/**
 * 16 real mathematical conjecture / structural query presets.
 * Every identifier is an exact property ID registered in `src/registry.rs`.
 */
export const FORMULA_PRESETS = Object.freeze([
  {
    id: 'expander-girth5',
    label: 'Girth ≥ 5 & Spectral Gap > 1.5',
    formula: 'girth >= 5 && spectral_gap > 1.5',
    description: 'High-girth graphs with strong spectral expansion (e.g. Petersen: girth=5, gap=2).',
  },
  {
    id: 'mycielski-style',
    label: 'Triangle-Free, χ ≥ 4',
    formula: 'chromatic_number >= 4 && is_triangle_free',
    description: 'Triangle-free graphs with high chromatic number (Mycielski / Grötzsch family).',
  },
  {
    id: 'compact-wiener',
    label: 'Compact Wiener & Diameter 2',
    formula: 'wiener_index <= 75 && diameter == 2',
    description: 'Small total pairwise distance with diameter exactly 2 (Petersen has W=75, diam=2).',
  },
  {
    id: 'high-energy',
    label: 'High Graph Energy',
    formula: 'graph_energy > 2 * size / order * 2',
    description: 'Graph energy strictly exceeding twice the average degree.',
  },
  {
    id: 'cubic-nonbip-bridgeless',
    label: 'Bridgeless Non-Bipartite Cubic',
    formula: 'is_cubic && !is_bipartite && is_bridgeless',
    description: 'Candidate family for snarks and non-3-edge-colorable cubic graphs.',
  },
  {
    id: 'snark-family',
    label: 'Snark Search',
    formula: 'is_snark || (is_cubic && is_bridgeless && chromatic_index == 4)',
    description: 'Bridgeless cubic graphs with chromatic index 4 (Vizing Class 2).',
  },
  {
    id: 'chi-gt-omega-tf',
    label: 'χ > ω & Triangle-Free',
    formula: 'chromatic_number > clique_number && is_triangle_free',
    description: 'Imperfect triangle-free graphs whose chromatic number exceeds clique number.',
  },
  {
    id: 'robust-regular',
    label: 'Algebraic Expander (Regular)',
    formula: 'algebraic_connectivity >= 2 && diameter <= 2 && is_regular',
    description: 'Regular graphs with Fiedler value ≥ 2 and diameter at most 2.',
  },
  {
    id: 'mantel-bound',
    label: 'Mantel Triangle-Free Check',
    formula: 'is_connected && num_triangles == 0 && size <= floor(order * order / 4)',
    description: 'Connected triangle-free graphs verified against Mantel bound floor(n²/4).',
  },
  {
    id: 'zagreb-spectral',
    label: 'Zagreb Sum ≥ 50 & ρ ≥ 3',
    formula: 'first_zagreb_index + second_zagreb_index >= 50 && spectral_radius >= 3',
    description: 'Chemical/spectral threshold combining M₁, M₂, and adjacency spectral radius.',
  },
  {
    id: 'large-indep-nonbip',
    label: 'Non-Bipartite with α ≥ n/2',
    formula: 'independence_number >= order / 2 && !is_bipartite',
    description: 'Non-bipartite graphs still containing an independent set of size at least n/2.',
  },
  {
    id: 'planar-2edge-girth4',
    label: 'Planar Bridgeless, Girth ≥ 4',
    formula: 'is_planar && num_bridges == 0 && girth >= 4',
    description: 'Triangle-free 2-edge-connected planar graphs (e.g. even cycles, cubes).',
  },
  {
    id: 'bip-perfect-matching',
    label: 'Bipartite with Perfect Matching',
    formula: 'max_matching_size * 2 == order && is_bipartite',
    description: 'Balanced bipartite graphs admitting a perfect matching (Hall-feasible).',
  },
  {
    id: 'nordhaus-gaddum',
    label: 'Nordhaus–Gaddum Bounds',
    formula: 'nordhaus_gaddum_sum >= 2 * sqrt(order) && nordhaus_gaddum_prod >= order',
    description: 'Verifies χ(G)+χ(Ḡ) ≥ 2√n and χ(G)·χ(Ḡ) ≥ n.',
  },
  {
    id: 'srg-3eig',
    label: 'Strongly Regular (≤ 3 Eigenvalues)',
    formula: 'is_strongly_regular && spectral_gap >= 1.5 && num_distinct_eigenvalues <= 3',
    description: 'Strongly regular graphs with strong gap and at most 3 distinct eigenvalues.',
  },
  {
    id: 'ham-girth5-noncomplete',
    label: 'Hamiltonian Girth ≥ 5',
    formula: 'is_hamiltonian && !is_complete && num_c4 == 0 && girth >= 5',
    description: 'Non-complete Hamiltonian graphs without triangles or 4-cycles.',
  },
]);

// ── Tokenizer ────────────────────────────────────────────────────────────────

function isWhitespace(ch) {
  return ch === ' ' || ch === '\t' || ch === '\n' || ch === '\r' || ch === '\f' || ch === '\v';
}

function isDigit(ch) {
  return ch >= '0' && ch <= '9';
}

function isIdentStart(ch) {
  return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || ch === '_';
}

function isIdentCont(ch) {
  return isIdentStart(ch) || isDigit(ch) || ch === "'";
}

function tokenize(src) {
  const tokens = [];
  let i = 0;
  const len = src.length;

  while (i < len) {
    const ch = src[i];
    if (isWhitespace(ch)) {
      i++;
      continue;
    }

    switch (ch) {
      case '(':
        tokens.push({ type: 'lparen', pos: i });
        i++;
        continue;
      case ')':
        tokens.push({ type: 'rparen', pos: i });
        i++;
        continue;
      case ',':
        tokens.push({ type: 'comma', pos: i });
        i++;
        continue;
      case '+':
        tokens.push({ type: 'plus', pos: i });
        i++;
        continue;
      case '-':
        tokens.push({ type: 'minus', pos: i });
        i++;
        continue;
      case '*':
        tokens.push({ type: 'star', pos: i });
        i++;
        continue;
      case '/':
        tokens.push({ type: 'slash', pos: i });
        i++;
        continue;
      case '%':
        tokens.push({ type: 'percent', pos: i });
        i++;
        continue;
      case '^':
        tokens.push({ type: 'caret', pos: i });
        i++;
        continue;
      case '&':
        if (i + 1 < len && src[i + 1] === '&') {
          tokens.push({ type: 'and', pos: i });
          i += 2;
          continue;
        }
        return { ok: false, error: `unexpected '&' at index ${i}; did you mean '&&'?` };
      case '|':
        if (i + 1 < len && src[i + 1] === '|') {
          tokens.push({ type: 'or', pos: i });
          i += 2;
          continue;
        }
        return { ok: false, error: `unexpected '|' at index ${i}; did you mean '||'?` };
      case '!':
        if (i + 1 < len && src[i + 1] === '=') {
          tokens.push({ type: 'ne', pos: i });
          i += 2;
        } else {
          tokens.push({ type: 'not', pos: i });
          i++;
        }
        continue;
      case '=':
        if (i + 1 < len && src[i + 1] === '=') {
          tokens.push({ type: 'eq', pos: i });
          i += 2;
        } else {
          tokens.push({ type: 'eq', pos: i });
          i++;
        }
        continue;
      case '<':
        if (i + 1 < len && src[i + 1] === '=') {
          tokens.push({ type: 'le', pos: i });
          i += 2;
        } else {
          tokens.push({ type: 'lt', pos: i });
          i++;
        }
        continue;
      case '>':
        if (i + 1 < len && src[i + 1] === '=') {
          tokens.push({ type: 'ge', pos: i });
          i += 2;
        } else {
          tokens.push({ type: 'gt', pos: i });
          i++;
        }
        continue;
      default:
        break;
    }

    if (isDigit(ch) || ch === '.') {
      const start = i;
      let seenDot = false;
      let seenDigit = false;
      while (i < len) {
        const c = src[i];
        if (isDigit(c)) {
          seenDigit = true;
          i++;
        } else if (c === '.' && !seenDot) {
          seenDot = true;
          i++;
        } else {
          break;
        }
      }
      if (!seenDigit) {
        return { ok: false, error: `invalid number literal '${src.slice(start, i)}' at index ${start}` };
      }
      // Optional scientific exponent: e.g. 1e-6, 2.5E+3
      if (i < len && (src[i] === 'e' || src[i] === 'E')) {
        const expStart = i;
        i++;
        if (i < len && (src[i] === '+' || src[i] === '-')) i++;
        const expDigits = i;
        while (i < len && isDigit(src[i])) i++;
        if (i === expDigits) {
          return { ok: false, error: `invalid exponent '${src.slice(expStart, i)}' at index ${expStart}` };
        }
      }
      const raw = src.slice(start, i);
      const val = Number(raw);
      if (!Number.isFinite(val)) {
        return { ok: false, error: `invalid number literal '${raw}' at index ${start}` };
      }
      tokens.push({ type: 'num', value: val, pos: start });
      continue;
    }

    if (isIdentStart(ch)) {
      const start = i;
      i++;
      while (i < len && isIdentCont(src[i])) i++;
      const raw = src.slice(start, i);
      const lower = raw.toLowerCase();
      if (lower === 'and') {
        tokens.push({ type: 'and', pos: start });
      } else if (lower === 'or') {
        tokens.push({ type: 'or', pos: start });
      } else if (lower === 'not') {
        tokens.push({ type: 'not', pos: start });
      } else if (raw === 'true') {
        tokens.push({ type: 'bool', value: true, pos: start });
      } else if (raw === 'false') {
        tokens.push({ type: 'bool', value: false, pos: start });
      } else {
        tokens.push({ type: 'ident', name: raw, pos: start });
      }
      continue;
    }

    return { ok: false, error: `unexpected character '${ch}' at index ${i}` };
  }

  return { ok: true, tokens };
}

// ── Built-in Functions ───────────────────────────────────────────────────────

const FUNCTIONS = {
  abs: { minArgs: 1, maxArgs: 1, fn: (a) => Math.abs(a[0]) },
  min: { minArgs: 1, maxArgs: Infinity, fn: (a) => Math.min(...a) },
  max: { minArgs: 1, maxArgs: Infinity, fn: (a) => Math.max(...a) },
  sqrt: {
    minArgs: 1,
    maxArgs: 1,
    fn: (a) => (a[0] < 0 ? { error: `sqrt() domain error: negative argument ${a[0]}` } : Math.sqrt(a[0])),
  },
  floor: { minArgs: 1, maxArgs: 1, fn: (a) => Math.floor(a[0]) },
  ceil: { minArgs: 1, maxArgs: 1, fn: (a) => Math.ceil(a[0]) },
  round: { minArgs: 1, maxArgs: 1, fn: (a) => Math.round(a[0]) },
  log: {
    minArgs: 1,
    maxArgs: 2,
    fn: (a) => {
      if (a[0] <= 0) return { error: `log() domain error: non-positive argument ${a[0]}` };
      if (a.length === 1) return Math.log10(a[0]);
      if (a[1] <= 0 || a[1] === 1) return { error: `log() invalid base ${a[1]}` };
      return Math.log(a[0]) / Math.log(a[1]);
    },
  },
  ln: {
    minArgs: 1,
    maxArgs: 1,
    fn: (a) => (a[0] <= 0 ? { error: `ln() domain error: non-positive argument ${a[0]}` } : Math.log(a[0])),
  },
  pow: { minArgs: 2, maxArgs: 2, fn: (a) => Math.pow(a[0], a[1]) },
};

// ── Parser ───────────────────────────────────────────────────────────────────

const CMP_MAP = {
  eq: '==',
  ne: '!=',
  lt: '<',
  le: '<=',
  gt: '>',
  ge: '>=',
};

/**
 * Parse a formula string into an AST and list of referenced variable names.
 * @param {string} src
 * @returns {{ ok: boolean, ast: object|null, variables: string[], error?: string }}
 */
export function parseFormula(src) {
  if (typeof src !== 'string') {
    return { ok: false, ast: null, variables: [], error: 'formula must be a string' };
  }
  const lex = tokenize(src);
  if (!lex.ok) {
    return { ok: false, ast: null, variables: [], error: lex.error };
  }
  const tokens = lex.tokens;
  if (tokens.length === 0) {
    return { ok: false, ast: null, variables: [], error: 'empty formula' };
  }

  let pos = 0;
  const varSet = new Set();

  const peek = () => (pos < tokens.length ? tokens[pos] : null);
  const consume = () => (pos < tokens.length ? tokens[pos++] : null);

  function parseOr() {
    let lhs = parseAnd();
    while (peek()?.type === 'or') {
      consume();
      const rhs = parseAnd();
      lhs = { kind: 'or', lhs, rhs };
    }
    return lhs;
  }

  function parseAnd() {
    let lhs = parseNot();
    while (peek()?.type === 'and') {
      consume();
      const rhs = parseNot();
      lhs = { kind: 'and', lhs, rhs };
    }
    return lhs;
  }

  function parseNot() {
    if (peek()?.type === 'not') {
      consume();
      return { kind: 'not', expr: parseNot() };
    }
    return parseCmp();
  }

  function parseCmp() {
    let lhs = parseAdd();
    const tok = peek();
    if (tok && tok.type in CMP_MAP) {
      consume();
      const op = CMP_MAP[tok.type];
      const rhs = parseAdd();
      lhs = { kind: 'cmp', op, lhs, rhs };
    }
    return lhs;
  }

  function parseAdd() {
    let lhs = parseMul();
    while (true) {
      const tok = peek();
      if (tok?.type === 'plus') {
        consume();
        lhs = { kind: 'bin', op: '+', lhs, rhs: parseMul() };
      } else if (tok?.type === 'minus') {
        consume();
        lhs = { kind: 'bin', op: '-', lhs, rhs: parseMul() };
      } else {
        break;
      }
    }
    return lhs;
  }

  function parseMul() {
    let lhs = parseUnary();
    while (true) {
      const tok = peek();
      if (tok?.type === 'star') {
        consume();
        lhs = { kind: 'bin', op: '*', lhs, rhs: parseUnary() };
      } else if (tok?.type === 'slash') {
        consume();
        lhs = { kind: 'bin', op: '/', lhs, rhs: parseUnary() };
      } else if (tok?.type === 'percent') {
        consume();
        lhs = { kind: 'bin', op: '%', lhs, rhs: parseUnary() };
      } else {
        break;
      }
    }
    return lhs;
  }

  function parseUnary() {
    const tok = peek();
    if (tok?.type === 'minus') {
      consume();
      return { kind: 'neg', expr: parseUnary() };
    }
    if (tok?.type === 'plus') {
      consume();
      return parseUnary();
    }
    return parsePow();
  }

  function parsePow() {
    const base = parsePrimary();
    if (peek()?.type === 'caret') {
      consume();
      // Right-associative; allows unary exponent such as 2^-3 while -2^2 parses as -(2^2)
      const exp = parseUnary();
      return { kind: 'bin', op: '^', lhs: base, rhs: exp };
    }
    return base;
  }

  function parsePrimary() {
    const tok = consume();
    if (!tok) {
      throw new Error('unexpected end of formula');
    }
    if (tok.type === 'num') {
      return { kind: 'num', value: tok.value };
    }
    if (tok.type === 'bool') {
      return { kind: 'bool', value: tok.value };
    }
    if (tok.type === 'ident') {
      if (peek()?.type === 'lparen') {
        const fnDef = Object.prototype.hasOwnProperty.call(FUNCTIONS, tok.name)
          ? FUNCTIONS[tok.name]
          : null;
        if (!fnDef) {
          throw new Error(`unknown function '${tok.name}' at index ${tok.pos}`);
        }
        consume(); // consume '('
        const args = [];
        if (peek()?.type !== 'rparen') {
          args.push(parseOr());
          while (peek()?.type === 'comma') {
            consume();
            args.push(parseOr());
          }
        }
        const close = consume();
        if (!close || close.type !== 'rparen') {
          throw new Error(`expected ')' to close '${tok.name}(...)'`);
        }
        if (args.length < fnDef.minArgs || args.length > fnDef.maxArgs) {
          const expected =
            fnDef.minArgs === fnDef.maxArgs
              ? `${fnDef.minArgs}`
              : fnDef.maxArgs === Infinity
                ? `at least ${fnDef.minArgs}`
                : `${fnDef.minArgs}–${fnDef.maxArgs}`;
          throw new Error(`function '${tok.name}' expects ${expected} argument(s), got ${args.length}`);
        }
        return { kind: 'call', name: tok.name, args };
      }
      varSet.add(tok.name);
      return { kind: 'var', name: tok.name };
    }
    if (tok.type === 'lparen') {
      const inner = parseOr();
      const close = consume();
      if (!close || close.type !== 'rparen') {
        throw new Error(`unclosed '(' at index ${tok.pos}`);
      }
      return inner;
    }
    throw new Error(`unexpected token '${describeToken(tok)}' at index ${tok.pos}`);
  }

  try {
    const ast = parseOr();
    const trailing = peek();
    if (trailing) {
      return {
        ok: false,
        ast: null,
        variables: [],
        error: `unexpected trailing token '${describeToken(trailing)}' at index ${trailing.pos}`,
      };
    }
    return { ok: true, ast, variables: Array.from(varSet) };
  } catch (err) {
    return {
      ok: false,
      ast: null,
      variables: [],
      error: err instanceof Error ? err.message : String(err),
    };
  }
}

function describeToken(tok) {
  switch (tok.type) {
    case 'num': return String(tok.value);
    case 'bool': return String(tok.value);
    case 'ident': return tok.name;
    case 'lparen': return '(';
    case 'rparen': return ')';
    case 'comma': return ',';
    case 'plus': return '+';
    case 'minus': return '-';
    case 'star': return '*';
    case 'slash': return '/';
    case 'percent': return '%';
    case 'caret': return '^';
    case 'and': return '&&';
    case 'or': return '||';
    case 'not': return '!';
    case 'eq': return '==';
    case 'ne': return '!=';
    case 'lt': return '<';
    case 'le': return '<=';
    case 'gt': return '>';
    case 'ge': return '>=';
    default: return tok.type;
  }
}

// ── Evaluator ────────────────────────────────────────────────────────────────

function lookupVar(valuesMap, name) {
  if (!valuesMap) {
    return { found: false };
  }
  const hasKey = (key) => {
    if (valuesMap instanceof Map) return valuesMap.has(key);
    return Object.prototype.hasOwnProperty.call(valuesMap, key);
  };
  const getKey = (key) => (valuesMap instanceof Map ? valuesMap.get(key) : valuesMap[key]);

  if (hasKey(name)) {
    return { found: true, value: getKey(name) };
  }
  if (Object.prototype.hasOwnProperty.call(FORMULA_ALIASES, name)) {
    const canonical = FORMULA_ALIASES[name];
    if (hasKey(canonical)) {
      return { found: true, value: getKey(canonical) };
    }
  }
  return { found: false };
}

function negateCmp(op) {
  switch (op) {
    case '==': return '!=';
    case '!=': return '==';
    case '<': return '>=';
    case '<=': return '>';
    case '>': return '<=';
    case '>=': return '<';
    default: return op;
  }
}

function compareValues(op, l, r) {
  if (typeof l === 'boolean' || typeof r === 'boolean') {
    if (op === '==') return { ok: true, value: l === r, penalty: l === r ? 0 : 1 };
    if (op === '!=') return { ok: true, value: l !== r, penalty: l !== r ? 0 : 1 };
    return { ok: false, error: `cannot apply '${op}' to boolean operand`, penalty: MISSING_PENALTY };
  }
  if (typeof l !== 'number' || typeof r !== 'number' || Number.isNaN(l) || Number.isNaN(r)) {
    return { ok: false, error: `cannot compare ${String(l)} ${op} ${String(r)}`, penalty: MISSING_PENALTY };
  }

  let satisfied = false;
  switch (op) {
    case '==': satisfied = l === r || Math.abs(l - r) <= EPS; break;
    case '!=': satisfied = Math.abs(l - r) > EPS; break;
    case '<': satisfied = l < r; break;
    case '<=': satisfied = l <= r + EPS; break;
    case '>': satisfied = l > r; break;
    case '>=': satisfied = l + EPS >= r; break;
    default: return { ok: false, error: `unknown comparison '${op}'`, penalty: MISSING_PENALTY };
  }

  if (satisfied) {
    return { ok: true, value: true, penalty: 0 };
  }

  let penalty = 1;
  switch (op) {
    case '<=': penalty = Math.max(0, l - r); break;
    case '>=': penalty = Math.max(0, r - l); break;
    case '==': penalty = Math.abs(l - r); break;
    case '!=': penalty = 1; break;
    case '<': penalty = Math.max(0.01, l - r + 0.01); break;
    case '>': penalty = Math.max(0.01, r - l + 0.01); break;
    default: penalty = 1;
  }
  return { ok: true, value: false, penalty: Math.min(penalty, MISSING_PENALTY) };
}

function evalNumNode(node, valuesMap) {
  const res = evalNode(node, valuesMap);
  if (!res.ok) return res;
  if (res.type !== 'num') {
    return { ok: false, error: `expected numeric value, got boolean (${res.value})`, penalty: MISSING_PENALTY };
  }
  return res;
}

function evalBoolNode(node, valuesMap) {
  const res = evalNode(node, valuesMap);
  if (!res.ok) return res;
  if (res.type !== 'bool') {
    return { ok: false, error: `expected boolean value, got number (${res.value})`, penalty: MISSING_PENALTY };
  }
  return res;
}

function evalNode(node, valuesMap) {
  switch (node.kind) {
    case 'num':
      return { ok: true, type: 'num', value: node.value, penalty: 0 };

    case 'bool':
      return { ok: true, type: 'bool', value: node.value, penalty: node.value ? 0 : 1 };

    case 'var': {
      const hit = lookupVar(valuesMap, node.name);
      if (!hit.found) {
        return { ok: false, type: 'num', value: null, penalty: MISSING_PENALTY, error: `unknown property '${node.name}'` };
      }
      if (typeof hit.value === 'boolean') {
        return { ok: true, type: 'bool', value: hit.value, penalty: hit.value ? 0 : 1 };
      }
      if (typeof hit.value === 'number') {
        const canonical = Object.prototype.hasOwnProperty.call(FORMULA_ALIASES, node.name)
          ? FORMULA_ALIASES[node.name]
          : node.name;
        const infinite = hit.value === Infinity && INFINITE_PROPERTIES.has(canonical);
        if (!Number.isFinite(hit.value) && !infinite) {
          return { ok: false, type: 'num', value: null, penalty: MISSING_PENALTY, error: `property '${node.name}' is not finite (${hit.value})` };
        }
        return { ok: true, type: 'num', value: hit.value, penalty: 0 };
      }
      return {
        ok: false,
        type: 'num',
        value: null,
        penalty: MISSING_PENALTY,
        error: `property '${node.name}' has unsupported value (${String(hit.value)})`,
      };
    }

    case 'neg': {
      const inner = evalNumNode(node.expr, valuesMap);
      if (!inner.ok) return inner;
      return { ok: true, type: 'num', value: -inner.value, penalty: 0 };
    }

    case 'bin': {
      const lhs = evalNumNode(node.lhs, valuesMap);
      if (!lhs.ok) return lhs;
      const rhs = evalNumNode(node.rhs, valuesMap);
      if (!rhs.ok) return rhs;
      const a = lhs.value;
      const b = rhs.value;
      let val;
      switch (node.op) {
        case '+': val = a + b; break;
        case '-': val = a - b; break;
        case '*': val = a * b; break;
        case '/':
          if (Math.abs(b) <= 1e-12) {
            return { ok: false, type: 'num', value: null, penalty: MISSING_PENALTY, error: 'division by zero' };
          }
          val = a / b;
          break;
        case '%':
          if (Math.abs(b) <= 1e-12) {
            return { ok: false, type: 'num', value: null, penalty: MISSING_PENALTY, error: 'modulo by zero' };
          }
          val = a % b;
          break;
        case '^':
          val = Math.pow(a, b);
          break;
        default:
          return { ok: false, type: 'num', value: null, penalty: MISSING_PENALTY, error: `unknown operator '${node.op}'` };
      }
      if (Number.isNaN(val)) {
        return { ok: false, type: 'num', value: null, penalty: MISSING_PENALTY, error: `undefined result for '${a} ${node.op} ${b}'` };
      }
      return { ok: true, type: 'num', value: val, penalty: 0 };
    }

    case 'call': {
      const fnDef = FUNCTIONS[node.name];
      const args = [];
      for (let i = 0; i < node.args.length; i++) {
        const arg = evalNumNode(node.args[i], valuesMap);
        if (!arg.ok) return arg;
        args.push(arg.value);
      }
      const out = fnDef.fn(args);
      if (typeof out === 'object' && out !== null && 'error' in out) {
        return { ok: false, type: 'num', value: null, penalty: MISSING_PENALTY, error: out.error };
      }
      if (Number.isNaN(out)) {
        return { ok: false, type: 'num', value: null, penalty: MISSING_PENALTY, error: `${node.name}() is undefined for these arguments` };
      }
      return { ok: true, type: 'num', value: out, penalty: 0 };
    }

    case 'cmp': {
      const lhs = evalNode(node.lhs, valuesMap);
      if (!lhs.ok) return { ok: false, type: 'bool', value: null, penalty: MISSING_PENALTY, error: lhs.error };
      const rhs = evalNode(node.rhs, valuesMap);
      if (!rhs.ok) return { ok: false, type: 'bool', value: null, penalty: MISSING_PENALTY, error: rhs.error };
      const c = compareValues(node.op, lhs.value, rhs.value);
      if (!c.ok) {
        return { ok: false, type: 'bool', value: null, penalty: MISSING_PENALTY, error: c.error };
      }
      return { ok: true, type: 'bool', value: c.value, penalty: c.penalty };
    }

    case 'not': {
      // Preserve smooth distance penalty when negating a numeric comparison.
      if (node.expr.kind === 'cmp') {
        const lhs = evalNode(node.expr.lhs, valuesMap);
        if (!lhs.ok) return { ok: false, type: 'bool', value: null, penalty: MISSING_PENALTY, error: lhs.error };
        const rhs = evalNode(node.expr.rhs, valuesMap);
        if (!rhs.ok) return { ok: false, type: 'bool', value: null, penalty: MISSING_PENALTY, error: rhs.error };
        const c = compareValues(negateCmp(node.expr.op), lhs.value, rhs.value);
        if (!c.ok) {
          return { ok: false, type: 'bool', value: null, penalty: MISSING_PENALTY, error: c.error };
        }
        return { ok: true, type: 'bool', value: c.value, penalty: c.penalty };
      }
      const inner = evalBoolNode(node.expr, valuesMap);
      if (!inner.ok) return { ok: false, type: 'bool', value: null, penalty: MISSING_PENALTY, error: inner.error };
      const val = !inner.value;
      return { ok: true, type: 'bool', value: val, penalty: val ? 0 : 1 };
    }

    case 'and': {
      const lhs = evalBoolNode(node.lhs, valuesMap);
      const rhs = evalBoolNode(node.rhs, valuesMap);
      if (lhs.ok && !lhs.value) {
        // Short-circuit boolean value to false; sum smooth penalties if RHS also yields one.
        const rPen = rhs.ok ? rhs.penalty : 0;
        return { ok: true, type: 'bool', value: false, penalty: lhs.penalty + rPen };
      }
      if (!lhs.ok) return { ok: false, type: 'bool', value: null, penalty: MISSING_PENALTY, error: lhs.error };
      if (!rhs.ok) return { ok: false, type: 'bool', value: null, penalty: MISSING_PENALTY, error: rhs.error };
      return {
        ok: true,
        type: 'bool',
        value: lhs.value && rhs.value,
        penalty: lhs.penalty + rhs.penalty,
      };
    }

    case 'or': {
      const lhs = evalBoolNode(node.lhs, valuesMap);
      if (lhs.ok && lhs.value) {
        // Short-circuit: satisfied with 0 penalty.
        return { ok: true, type: 'bool', value: true, penalty: 0 };
      }
      const rhs = evalBoolNode(node.rhs, valuesMap);
      if (rhs.ok && rhs.value) {
        return { ok: true, type: 'bool', value: true, penalty: 0 };
      }
      if (!lhs.ok) return { ok: false, type: 'bool', value: null, penalty: MISSING_PENALTY, error: lhs.error };
      if (!rhs.ok) return { ok: false, type: 'bool', value: null, penalty: MISSING_PENALTY, error: rhs.error };
      return {
        ok: true,
        type: 'bool',
        value: false,
        penalty: Math.min(lhs.penalty, rhs.penalty),
      };
    }

    default:
      return { ok: false, type: 'num', value: null, penalty: MISSING_PENALTY, error: `unknown AST node '${node.kind}'` };
  }
}

/**
 * Check that every property in `ast` exists and that operands have the right type, without
 * needing a graph. A formula that passes is accepted by the Rust solver as well.
 * @param {object} ast
 * @param {(id: string) => 'bool'|'num'|undefined} kindOf kind of a registered property ID
 * @returns {{ ok: boolean, type?: 'bool'|'num', error?: string }}
 */
export function checkFormula(ast, kindOf) {
  const typeOf = (node) => {
    switch (node.kind) {
      case 'num':
      case 'bool':
        return node.kind;
      case 'var': {
        const alias = Object.prototype.hasOwnProperty.call(FORMULA_ALIASES, node.name)
          ? FORMULA_ALIASES[node.name]
          : undefined;
        const kind = kindOf(node.name) ?? (alias && kindOf(alias));
        if (!kind) throw new Error(`unknown property '${node.name}'`);
        return kind;
      }
      case 'neg':
        return expect(node.expr, 'num');
      case 'bin':
        expect(node.lhs, 'num');
        return expect(node.rhs, 'num');
      case 'call':
        for (const arg of node.args) expect(arg, 'num');
        return 'num';
      case 'not':
        return expect(node.expr, 'bool');
      case 'and':
      case 'or':
        expect(node.lhs, 'bool');
        return expect(node.rhs, 'bool');
      case 'cmp': {
        const type = typeOf(node.lhs);
        if (typeOf(node.rhs) !== type) {
          throw new Error(`'${node.op}' compares a number with a true/false value`);
        }
        if (type === 'bool' && node.op !== '==' && node.op !== '!=') {
          throw new Error(`'${node.op}' needs numbers; compare true/false values with == or !=`);
        }
        return 'bool';
      }
      default:
        throw new Error(`unknown AST node '${node.kind}'`);
    }
  };
  const expect = (node, type) => {
    if (typeOf(node) !== type) {
      const what = node.kind === 'var' ? `'${node.name}'` : 'part of the formula';
      throw new Error(
        type === 'num'
          ? `${what} is true or false and cannot be used as a number`
          : `${what} is a number, not a condition; compare it with something`,
      );
    }
    return type;
  };
  try {
    return { ok: true, type: typeOf(ast) };
  } catch (err) {
    return { ok: false, error: err instanceof Error ? err.message : String(err) };
  }
}

/**
 * Evaluate a parsed AST or raw formula string against a map/object of property values.
 * @param {object|string} astOrSrc
 * @param {Record<string, number|boolean>|Map<string, number|boolean>} valuesMap
 * @returns {{ ok: boolean, value: boolean|number|null, penalty: number, type: 'bool'|'num', error?: string }}
 */
export function evalFormula(astOrSrc, valuesMap = {}) {
  let ast = astOrSrc;
  if (typeof astOrSrc === 'string') {
    const parsed = parseFormula(astOrSrc);
    if (!parsed.ok) {
      return { ok: false, value: null, penalty: MISSING_PENALTY, type: 'bool', error: parsed.error };
    }
    ast = parsed.ast;
  } else if (!ast || typeof ast !== 'object' || !('kind' in ast)) {
    return { ok: false, value: null, penalty: MISSING_PENALTY, type: 'bool', error: 'invalid AST passed to evalFormula' };
  }

  return evalNode(ast, valuesMap);
}
