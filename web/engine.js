/**
 * findagraph — graph data for the page: storage, `graph6`, layouts, drawing data and builders.
 *
 * Stores simple undirected graphs as adjacency bit rows in a flat Uint32Array with
 * `rowWords(n)` 32-bit words per vertex. Properties and searches are not computed here: they come
 * from the Rust engine in `findagraph.wasm`.
 *
 * Standard ES module. Zero external dependencies.
 */

export const MAX_N = 16000; // MAX_VERTICES in src/graph.rs

/** Number of 32-bit words in one adjacency row of a graph on `n` vertices. */
export function rowWords(n) {
  return Math.max(2, Math.ceil(n / 32));
}
const G6_OFFSET = 63;
const G6_MAX_SMALL_N = 62;

// ---------------------------------------------------------------------------
// Fast 32-bit utilities & deterministic PRNG
// ---------------------------------------------------------------------------

function popcount32(x) {
  x = x - ((x >>> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function ctz32(x) {
  return 31 - Math.clz32(x & -x);
}

/**
 * Deterministic fast PRNG (Mulberry32).
 */
export function createRng(seed = 2026) {
  let state = (seed >>> 0) || 0x9e3779b9;
  return {
    next() {
      state = (state + 0x6d2b79f5) >>> 0;
      let t = Math.imul(state ^ (state >>> 15), 1 | state);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    },
    int(bound) {
      if (bound <= 0) return 0;
      return Math.floor(this.next() * bound);
    },
  };
}

function assertVertex(g, u) {
  if (!Number.isInteger(u) || u < 0 || u >= g.n) {
    throw new RangeError(`Vertex index ${u} out of bounds for n=${g.n}`);
  }
}

// ---------------------------------------------------------------------------
// 1. Graph structure
// ---------------------------------------------------------------------------

/**
 * Create an empty simple undirected graph on `n` vertices (0 <= n <= MAX_N).
 * Representation: `{ n, words, adj: Uint32Array(n * words) }` where row `u` starts at
 * `adj[words*u]`, lowest vertices first. `words` is 2 up to 64 vertices.
 */
export function createGraph(n = 0) {
  const vn = Math.trunc(n);
  if (vn < 0 || vn > MAX_N) {
    throw new RangeError(`Graph order n=${n} must be in [0, ${MAX_N}]`);
  }
  const words = rowWords(vn);
  return {
    n: vn,
    words,
    adj: new Uint32Array(vn * words),
  };
}

/**
 * Return true iff undirected edge (u, v) is present in `g`.
 */
export function hasEdge(g, u, v) {
  if (u === v || u < 0 || v < 0 || u >= g.n || v >= g.n) return false;
  const word = g.adj[g.words * u + (v >>> 5)];
  return ((word >>> (v & 31)) & 1) === 1;
}

/**
 * Add undirected edge (u, v). Returns true if the edge was newly added.
 */
export function addEdge(g, u, v) {
  assertVertex(g, u);
  assertVertex(g, v);
  if (u === v) return false;
  const iu = g.words * u + (v >>> 5);
  const bu = 1 << (v & 31);
  if ((g.adj[iu] & bu) !== 0) return false;
  g.adj[iu] |= bu;
  g.adj[g.words * v + (u >>> 5)] |= 1 << (u & 31);
  return true;
}

/**
 * Remove undirected edge (u, v). Returns true if the edge existed and was removed.
 */
export function removeEdge(g, u, v) {
  assertVertex(g, u);
  assertVertex(g, v);
  if (u === v) return false;
  const iu = g.words * u + (v >>> 5);
  const bu = 1 << (v & 31);
  if ((g.adj[iu] & bu) === 0) return false;
  g.adj[iu] &= ~bu;
  g.adj[g.words * v + (u >>> 5)] &= ~(1 << (u & 31));
  return true;
}

/**
 * Toggle undirected edge (u, v). Returns true if the edge is now present, false if removed.
 */
export function toggleEdge(g, u, v) {
  assertVertex(g, u);
  assertVertex(g, v);
  if (u === v) return false;
  const iu = g.words * u + (v >>> 5);
  const bu = 1 << (v & 31);
  const exists = (g.adj[iu] & bu) !== 0;
  if (exists) {
    g.adj[iu] &= ~bu;
    g.adj[g.words * v + (u >>> 5)] &= ~(1 << (u & 31));
    return false;
  }
  g.adj[iu] |= bu;
  g.adj[g.words * v + (u >>> 5)] |= 1 << (u & 31);
  return true;
}

/** Degree of vertex `u`. */
function rowDegree(g, u) {
  let d = 0;
  for (let i = g.words * u, end = i + g.words; i < end; i++) d += popcount32(g.adj[i]);
  return d;
}

/**
 * Array of vertex degrees in index order [deg(0), deg(1), ..., deg(n-1)].
 */
export function degrees(g) {
  const out = new Array(g.n);
  for (let u = 0; u < g.n; u++) out[u] = rowDegree(g, u);
  return out;
}

/**
 * Degree sequence of `g`, sorted descending (standard graph-theoretic convention).
 */
export function degreeSequence(g) {
  return degrees(g).sort((a, b) => b - a);
}

/**
 * List of undirected edges `[u, v]` with `u < v`.
 */
export function edgeList(g) {
  const edges = [];
  for (let u = 0; u < g.n; u++) {
    forEachNeighbor(g, u, (v) => {
      if (v > u) edges.push([u, v]);
    });
  }
  return edges;
}

/**
 * Neighbors of vertex `u` in ascending vertex index order.
 */
export function neighbors(g, u) {
  assertVertex(g, u);
  const nbrs = [];
  forEachNeighbor(g, u, (v) => nbrs.push(v));
  return nbrs;
}

/**
 * Return the complement graph of `g` (same vertex count, edges flipped for u != v).
 */
export function complement(g) {
  const { n, words } = g;
  const c = createGraph(n);
  for (let u = 0; u < n; u++) {
    const row = words * u;
    for (let w = 0; w < words; w++) {
      const bits = Math.max(0, Math.min(32, n - 32 * w));
      const mask = bits === 32 ? 0xffffffff : (1 << bits) - 1;
      c.adj[row + w] = ~g.adj[row + w] & mask;
    }
    c.adj[row + (u >>> 5)] &= ~(1 << (u & 31));
  }
  return c;
}

/**
 * Degree-preserving 2-switch: replaces edges (u, v) and (x, y) with (u, y) and (x, v).
 * Returns true if the move was valid and applied, false otherwise.
 */
export function twoSwitch(g, u, v, x, y) {
  if (u === v || u === x || u === y || v === x || v === y || x === y) return false;
  if (!hasEdge(g, u, v) || !hasEdge(g, x, y)) return false;
  if (hasEdge(g, u, y) || hasEdge(g, x, v)) return false;
  removeEdge(g, u, v);
  removeEdge(g, x, y);
  addEdge(g, u, y);
  addEdge(g, x, v);
  return true;
}

/**
 * Iterate all neighbors of `u` via callback `fn(v)` with zero allocations.
 */
function forEachNeighbor(g, u, fn) {
  const row = g.words * u;
  for (let w = 0; w < g.words; w++) {
    let bits = g.adj[row + w];
    while (bits !== 0) {
      fn(32 * w + ctz32(bits));
      bits &= bits - 1;
    }
  }
}

// ---------------------------------------------------------------------------
// 2. Standard Brendan McKay graph6 codec
// ---------------------------------------------------------------------------

/**
 * Encode graph `g` as a standard nauty / House-of-Graphs `graph6` ASCII string.
 * Uses the 1-byte header up to n = 62 and the 4-byte `~` header above.
 */
export function encodeGraph6(g) {
  const n = g.n;
  if (n > MAX_N) {
    throw new RangeError(`graph6 encoder supports n <= ${MAX_N}, got ${n}`);
  }
  const header =
    n <= G6_MAX_SMALL_N
      ? [n + G6_OFFSET]
      : [126, (n >>> 12) + G6_OFFSET, ((n >>> 6) & 0x3f) + G6_OFFSET, (n & 0x3f) + G6_OFFSET];
  const offset = header.length;
  const bytes = new Uint8Array(offset + Math.ceil((n * (n - 1)) / 12));
  bytes.fill(G6_OFFSET);
  bytes.set(header);
  for (let j = 1; j < n; j++) {
    const column = (j * (j - 1)) / 2;
    forEachNeighbor(g, j, (i) => {
      if (i < j) {
        const bit = column + i;
        bytes[offset + Math.floor(bit / 6)] += 32 >> (bit % 6);
      }
    });
  }
  return new TextDecoder().decode(bytes);
}

/**
 * Decode a standard `graph6` ASCII string into a graph (0 <= n <= MAX_N).
 * Strips surrounding whitespace / newlines and validates header, byte range, and length.
 */
export function decodeGraph6(str) {
  if (typeof str !== "string") {
    throw new TypeError("graph6 input must be a string");
  }
  const s = str.trim();
  if (s.length === 0) {
    throw new Error("Empty graph6 string");
  }
  for (let i = 0; i < s.length; i++) {
    const code = s.charCodeAt(i);
    if (code < G6_OFFSET || code > 126) {
      throw new Error(`Invalid graph6 byte ${code} at index ${i} (expected 63..126)`);
    }
  }

  let n;
  let offset;
  if (s.charCodeAt(0) === 126) {
    if (s.length < 4) {
      throw new Error("Truncated extended graph6 header (expected 4 bytes)");
    }
    if (s.charCodeAt(1) === 126) {
      throw new Error(`graph6 vertex count exceeds engine maximum (n <= ${MAX_N})`);
    }
    n =
      ((s.charCodeAt(1) - G6_OFFSET) << 12) |
      ((s.charCodeAt(2) - G6_OFFSET) << 6) |
      (s.charCodeAt(3) - G6_OFFSET);
    offset = 4;
  } else {
    n = s.charCodeAt(0) - G6_OFFSET;
    offset = 1;
  }

  if (n > MAX_N) {
    throw new Error(`graph6 vertex count n=${n} exceeds engine maximum (${MAX_N})`);
  }

  const numBits = (n * (n - 1)) / 2;
  const expectedLen = Math.ceil(numBits / 6);
  const payloadLen = s.length - offset;
  if (payloadLen !== expectedLen) {
    throw new Error(
      `Invalid graph6 payload length ${payloadLen} for n=${n} (expected ${expectedLen})`
    );
  }

  const g = createGraph(n);
  // Column j of the upper triangle starts at bit j(j-1)/2.
  let j = 1;
  let columnEnd = 1;
  for (let k = 0; k < payloadLen; k++) {
    const val = s.charCodeAt(offset + k) - G6_OFFSET;
    if (val === 0) continue;
    for (let b = 0; b < 6; b++) {
      if (((val >>> (5 - b)) & 1) === 0) continue;
      const bit = 6 * k + b;
      if (bit >= numBits) break;
      while (bit >= columnEnd) {
        j++;
        columnEnd += j;
      }
      addEdge(g, bit - (columnEnd - j), j);
    }
  }
  return g;
}

// ---------------------------------------------------------------------------
// 3. Spectral embedding, with a symmetric eigensolver (Jacobi)
// ---------------------------------------------------------------------------

/**
 * Normalize a 2D array or flat row-major typed array into `{ n, data: Float64Array }`.
 */
function normalizeSymmetricMatrix(matrix) {
  if (!matrix || matrix.length === 0) {
    return { n: 0, data: new Float64Array(0) };
  }
  if (Array.isArray(matrix) && Array.isArray(matrix[0])) {
    const n = matrix.length;
    const data = new Float64Array(n * n);
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        const val = 0.5 * (matrix[i][j] + matrix[j][i]);
        data[i * n + j] = val;
      }
    }
    return { n, data };
  }
  const len = matrix.length;
  const n = Math.round(Math.sqrt(len));
  if (n * n !== len) {
    throw new Error(`Expected square matrix, got length ${len}`);
  }
  const data = new Float64Array(len);
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      data[i * n + j] = 0.5 * (matrix[i * n + j] + matrix[j * n + i]);
    }
  }
  return { n, data };
}

/**
 * Classical cyclic Jacobi eigensolver for a real symmetric matrix.
 * Returns `{ values: number[], vectors: number[][] }` sorted **descending**
 * by eigenvalue (`values[0] >= values[1] >= ... >= values[n-1]`).
 * `vectors[k]` is the unit eigenvector associated with `values[k]`.
 */
export function symmetricEigen(matrix) {
  const { n, data: a } = normalizeSymmetricMatrix(matrix);
  if (n === 0) return { values: [], vectors: [] };
  if (n === 1) return { values: [a[0]], vectors: [[1]] };

  // V stores eigenvectors as columns: V[row * n + col]
  const v = new Float64Array(n * n);
  for (let i = 0; i < n; i++) v[i * n + i] = 1;

  const maxSweeps = 100;
  const eps = 1e-13;

  for (let sweep = 0; sweep < maxSweeps; sweep++) {
    // Track largest off-diagonal magnitude
    let maxOff = 0;
    for (let p = 0; p < n - 1; p++) {
      const rp = p * n;
      for (let q = p + 1; q < n; q++) {
        const av = Math.abs(a[rp + q]);
        if (av > maxOff) maxOff = av;
      }
    }
    if (maxOff <= eps) break;

    for (let p = 0; p < n - 1; p++) {
      for (let q = p + 1; q < n; q++) {
        const apq = a[p * n + q];
        if (Math.abs(apq) <= eps * 0.1) continue;

        const app = a[p * n + p];
        const aqq = a[q * n + q];
        const tau = (aqq - app) / (2 * apq);
        const t =
          tau >= 0
            ? 1 / (tau + Math.sqrt(1 + tau * tau))
            : -1 / (-tau + Math.sqrt(1 + tau * tau));
        const c = 1 / Math.sqrt(1 + t * t);
        const s = t * c;

        a[p * n + p] = app - t * apq;
        a[q * n + q] = aqq + t * apq;
        a[p * n + q] = 0;
        a[q * n + p] = 0;

        for (let r = 0; r < n; r++) {
          if (r === p || r === q) continue;
          const arp = a[r * n + p];
          const arq = a[r * n + q];
          const nrp = c * arp - s * arq;
          const nrq = s * arp + c * arq;
          a[r * n + p] = nrp;
          a[p * n + r] = nrp;
          a[r * n + q] = nrq;
          a[q * n + r] = nrq;
        }

        for (let r = 0; r < n; r++) {
          const vrp = v[r * n + p];
          const vrq = v[r * n + q];
          v[r * n + p] = c * vrp - s * vrq;
          v[r * n + q] = s * vrp + c * vrq;
        }
      }
    }
  }

  const order = Array.from({ length: n }, (_, i) => i);
  order.sort((i, j) => a[j * n + j] - a[i * n + i]);

  const values = order.map((idx) => {
    const val = a[idx * n + idx];
    return Math.abs(val) < 1e-12 ? 0 : val;
  });
  const vectors = order.map((idx) => {
    const vec = new Array(n);
    for (let r = 0; r < n; r++) vec[r] = v[r * n + idx];
    return vec;
  });

  return { values, vectors };
}

function buildLaplacianMatrix(g) {
  const n = g.n;
  const mat = new Float64Array(n * n);
  for (let u = 0; u < n; u++) {
    const row = u * n;
    let deg = 0;
    forEachNeighbor(g, u, (v) => {
      mat[row + v] = -1;
      deg++;
    });
    mat[row + u] = deg;
  }
  return mat;
}

/**
 * Compute 2D spectral embedding of `g` using the 2nd & 3rd smallest
 * combinatorial Laplacian eigenvectors (Fiedler coordinates).
 *
 * Returns `{ positions: Array<{x, y}>, eigenvalues: number[], fiedlerValue: number }`.
 * Coordinates are centered at (0, 0) and normalized to fit within [-1, 1].
 */
export function spectralEmbedding(g) {
  const n = g.n;
  if (n === 0) {
    return { positions: [], eigenvalues: [], fiedlerValue: 0 };
  }
  if (n === 1) {
    return { positions: [{ x: 0, y: 0 }], eigenvalues: [0], fiedlerValue: 0 };
  }
  if (n === 2) {
    const eig = symmetricEigen(buildLaplacianMatrix(g));
    const asc = eig.values.slice().reverse();
    return {
      positions: [
        { x: -1, y: 0 },
        { x: 1, y: 0 },
      ],
      eigenvalues: asc,
      fiedlerValue: asc[1] ?? 0,
    };
  }

  const eig = symmetricEigen(buildLaplacianMatrix(g));
  const ascValues = eig.values.slice().reverse();
  const ascVectors = eig.vectors.slice().reverse();

  // Skip index 0 (the constant eigenvector with eigenvalue 0).
  const vx = ascVectors[1];
  const vy = ascVectors[2] ?? ascVectors[1];

  let maxAbs = 0;
  for (let i = 0; i < n; i++) {
    const ax = Math.abs(vx[i]);
    const ay = Math.abs(vy[i]);
    if (ax > maxAbs) maxAbs = ax;
    if (ay > maxAbs) maxAbs = ay;
  }

  const positions = new Array(n);
  if (maxAbs < 1e-10) {
    // Degenerate fallback: circle layout
    for (let i = 0; i < n; i++) {
      const ang = (2 * Math.PI * i) / n - Math.PI / 2;
      positions[i] = { x: Math.cos(ang), y: Math.sin(ang) };
    }
  } else {
    for (let i = 0; i < n; i++) {
      positions[i] = {
        x: vx[i] / maxAbs,
        y: vy[i] / maxAbs,
      };
    }
  }

  return {
    positions,
    eigenvalues: ascValues,
    fiedlerValue: ascValues[1] ?? 0,
  };
}

// ---------------------------------------------------------------------------
// 4. Drawing data
// ---------------------------------------------------------------------------

/** Side (0 or 1) of each vertex in a proper 2-coloring, or null if there is none. */
function twoColoring(g) {
  const color = new Array(g.n).fill(-1);
  for (let s = 0; s < g.n; s++) {
    if (color[s] !== -1) continue;
    color[s] = 0;
    const queue = [s];
    for (let head = 0; head < queue.length; head++) {
      const u = queue[head];
      let conflict = false;
      forEachNeighbor(g, u, (v) => {
        if (color[v] === -1) {
          color[v] = 1 - color[u];
          queue.push(v);
        } else if (color[v] === color[u]) {
          conflict = true;
        }
      });
      if (conflict) return null;
    }
  }
  return color;
}

/** Bridges `[u, v]` with `u < v`, by Tarjan's O(n + m) algorithm without recursion. */
function findBridges(g) {
  const n = g.n;
  const nbrLists = Array.from({ length: n }, (_, u) => neighbors(g, u));
  const disc = new Int32Array(n);
  const low = new Int32Array(n);
  const parent = new Int32Array(n).fill(-1);
  const nextIdx = new Int32Array(n);
  const bridges = [];
  let timer = 0;

  for (let root = 0; root < n; root++) {
    if (disc[root] !== 0) continue;
    disc[root] = low[root] = ++timer;
    const stack = [root];
    while (stack.length > 0) {
      const u = stack[stack.length - 1];
      if (nextIdx[u] < nbrLists[u].length) {
        const v = nbrLists[u][nextIdx[u]++];
        if (disc[v] === 0) {
          parent[v] = u;
          disc[v] = low[v] = ++timer;
          stack.push(v);
        } else if (v !== parent[u] && disc[v] < low[u]) {
          low[u] = disc[v];
        }
      } else {
        stack.pop();
        const p = parent[u];
        if (p !== -1) {
          if (low[u] < low[p]) low[p] = low[u];
          if (low[u] > disc[p]) bridges.push(p < u ? [p, u] : [u, p]);
        }
      }
    }
  }
  return bridges;
}

/** What the canvas and the export controls need to know about `g` right away. */
export function drawingData(g) {
  const degs = degrees(g);
  return {
    n: g.n,
    m: degs.reduce((sum, d) => sum + d, 0) / 2,
    degrees: degs,
    colorClasses: twoColoring(g),
    bridges: findBridges(g),
    graph6: encodeGraph6(g),
  };
}

// ---------------------------------------------------------------------------
// 5. Constructive builders & curated specimens
// ---------------------------------------------------------------------------

/**
 * Realize a simple graph with the exact degree sequence via Havel-Hakimi.
 * Returns null if the sequence is not graphical.
 */
export function havelHakimi(seq) {
  const n = seq.length;
  if (n > MAX_N) return null;
  let sum = 0;
  for (let i = 0; i < n; i++) {
    const d = Math.trunc(seq[i]);
    if (d < 0 || d >= n) return null;
    sum += d;
  }
  if (sum % 2 !== 0) return null;

  const rem = seq.map((d, idx) => [Math.trunc(d), idx]);
  const g = createGraph(n);

  while (true) {
    rem.sort((a, b) => b[0] - a[0]);
    if (rem.length === 0 || rem[0][0] === 0) break;
    const [d, u] = rem.shift();
    if (d > rem.length) return null;
    for (let i = 0; i < d; i++) {
      if (rem[i][0] <= 0) return null;
      rem[i][0] -= 1;
      addEdge(g, u, rem[i][1]);
    }
  }
  return g;
}

/**
 * Build a `k`-regular circulant graph on `n` vertices.
 */
export function regularCirculant(n, k) {
  if (n <= 0 || n > MAX_N || k < 0 || k >= n || (n * k) % 2 !== 0) return null;
  const g = createGraph(n);
  const half = Math.floor(k / 2);
  for (let u = 0; u < n; u++) {
    for (let d = 1; d <= half; d++) {
      addEdge(g, u, (u + d) % n);
    }
  }
  if (k % 2 === 1) {
    const opp = n / 2;
    for (let u = 0; u < opp; u++) {
      addEdge(g, u, u + opp);
    }
  }
  return g;
}

/**
 * Build a `k`-regular bipartite graph on `n` (even) vertices.
 */
export function regularBipartite(n, k) {
  if (n < 2 || n > MAX_N || n % 2 !== 0) return null;
  const h = n / 2;
  if (k < 0 || k > h) return null;
  const g = createGraph(n);
  for (let u = 0; u < h; u++) {
    for (let i = 0; i < k; i++) {
      addEdge(g, u, ((u + i) % h) + h);
    }
  }
  return g;
}

/**
 * Build a random `k`-regular graph by seeding a regular circulant and
 * performing random degree-preserving 2-switches.
 */
export function randomRegular(n, k, seed = Date.now()) {
  const g = regularCirculant(n, k);
  if (!g) return null;
  const edges = edgeList(g);
  if (edges.length < 2) return g;
  const rng = createRng(seed);
  const swaps = Math.max(100, edges.length * 16);
  for (let s = 0; s < swaps; s++) {
    const i = rng.int(edges.length);
    let j = rng.int(edges.length - 1);
    if (j >= i) j++;
    const [u, v] = edges[i];
    const [x0, y0] = edges[j];
    const [x, y] = rng.next() < 0.5 ? [x0, y0] : [y0, x0];
    if (twoSwitch(g, u, v, x, y)) {
      edges[i] = [u, y];
      edges[j] = [x, v];
    }
  }
  return g;
}
