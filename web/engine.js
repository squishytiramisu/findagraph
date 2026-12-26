/**
 * findagraph — Pure JavaScript zero-dependency graph engine for GitHub Pages.
 *
 * Stores simple undirected graphs as adjacency bit rows in a flat Uint32Array with
 * `rowWords(n)` 32-bit words per vertex. The exact algorithms written for two-word rows
 * (`computeInvariants`, the JS synthesizer and the `props_*` modules) stop at MAX_JS_N;
 * larger graphs are analysed by the WASM engine.
 *
 * Standard ES module. Zero external dependencies.
 */

export const MAX_N = 16000; // MAX_VERTICES in src/graph.rs

/** Largest graph the pure-JS algorithms handle. */
export const MAX_JS_N = 64;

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

function shuffleArray(arr, rng) {
  for (let i = arr.length - 1; i > 0; i--) {
    const j = rng.int(i + 1);
    const tmp = arr[i];
    arr[i] = arr[j];
    arr[j] = tmp;
  }
  return arr;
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
 * Return a deep clone of graph `g`.
 */
export function cloneGraph(g) {
  return {
    n: g.n,
    words: g.words,
    adj: g.adj.slice(),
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

/**
 * Degree of vertex `u`.
 */
export function degree(g, u) {
  assertVertex(g, u);
  return rowDegree(g, u);
}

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
 * Total number of undirected edges `m`.
 */
export function edgeCount(g) {
  let sum = 0;
  for (let i = 0; i < g.adj.length; i++) {
    sum += popcount32(g.adj[i]);
  }
  return sum >>> 1;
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
// 3. Exact real symmetric eigensolver (Jacobi) & spectral embedding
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

/**
 * Return all eigenvalues of a real symmetric matrix sorted **descending**.
 */
export function symmetricEigenvalues(matrix) {
  return symmetricEigen(matrix).values;
}

function buildAdjacencyMatrix(g) {
  const n = g.n;
  const mat = new Float64Array(n * n);
  for (let u = 0; u < n; u++) {
    const row = u * n;
    forEachNeighbor(g, u, (v) => {
      mat[row + v] = 1;
    });
  }
  return mat;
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
 * Adjacency matrix eigenvalues of `g`, sorted **descending**.
 */
export function adjacencySpectrum(g) {
  if (g.n === 0) return [];
  if (g.n === 1) return [0];
  return symmetricEigenvalues(buildAdjacencyMatrix(g));
}

/**
 * Combinatorial Laplacian (`L = D - A`) eigenvalues of `g`, sorted **ascending**.
 */
export function laplacianSpectrum(g) {
  if (g.n === 0) return [];
  if (g.n === 1) return [0];
  return symmetricEigenvalues(buildLaplacianMatrix(g)).reverse();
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
// 4. Exact graph invariants
// ---------------------------------------------------------------------------

function computeComponentsAndBipartition(g) {
  const n = g.n;
  const color = new Int8Array(n); // -1 unvisited, 0 left, 1 right
  color.fill(-1);
  const components = [];
  let bipartite = true;
  const queue = new Int32Array(n);

  for (let s = 0; s < n; s++) {
    if (color[s] !== -1) continue;
    color[s] = 0;
    let head = 0;
    let tail = 0;
    queue[tail++] = s;
    const comp = [];
    while (head < tail) {
      const u = queue[head++];
      comp.push(u);
      const nextColor = 1 - color[u];
      forEachNeighbor(g, u, (v) => {
        if (color[v] === -1) {
          color[v] = nextColor;
          queue[tail++] = v;
        } else if (color[v] !== nextColor) {
          bipartite = false;
        }
      });
    }
    components.push(comp);
  }

  let bipartition = null;
  let colorClasses = null;
  if (bipartite) {
    const left = [];
    const right = [];
    colorClasses = new Array(n);
    for (let u = 0; u < n; u++) {
      colorClasses[u] = color[u];
      if (color[u] === 0) left.push(u);
      else right.push(u);
    }
    bipartition = [left, right];
  }

  return {
    components,
    componentCount: components.length,
    connected: n <= 1 ? true : components.length === 1,
    bipartite,
    bipartition,
    colorClasses,
  };
}

function countTriangles(g) {
  const n = g.n;
  let total = 0;
  for (let u = 0; u < n; u++) {
    const ulo = g.adj[2 * u];
    const uhi = g.adj[2 * u + 1];
    // Iterate v > u adjacent to u
    let vlo = ulo;
    while (vlo !== 0) {
      const v = ctz32(vlo);
      vlo &= vlo - 1;
      if (v <= u) continue;
      // Count common neighbors w > v
      let clo = ulo & g.adj[2 * v];
      let chi = uhi & g.adj[2 * v + 1];
      if (v < 31) {
        clo &= (~0 << (v + 1)) >>> 0;
      } else if (v === 31) {
        clo = 0;
      } else if (v < 63) {
        clo = 0;
        chi &= (~0 << (v - 31)) >>> 0;
      } else {
        clo = 0;
        chi = 0;
      }
      total += popcount32(clo) + popcount32(chi);
    }
    let vhi = uhi;
    while (vhi !== 0) {
      const v = 32 + ctz32(vhi);
      vhi &= vhi - 1;
      if (v <= u) continue;
      let chi = uhi & g.adj[2 * v + 1];
      if (v < 63) {
        chi &= (~0 << (v - 31)) >>> 0;
      } else {
        chi = 0;
      }
      total += popcount32(chi);
    }
  }
  return total;
}

/**
 * Exact girth (length of shortest cycle) via BFS from every vertex,
 * or `Infinity` if the graph is acyclic (forest / tree / empty).
 */
export function computeGirth(g) {
  const n = g.n;
  if (n < 3) return Infinity;
  let best = Infinity;
  const dist = new Int32Array(n);
  const parent = new Int32Array(n);
  const queue = new Int32Array(n);

  for (let s = 0; s < n; s++) {
    dist.fill(-1);
    parent.fill(-1);
    let head = 0;
    let tail = 0;
    dist[s] = 0;
    queue[tail++] = s;

    while (head < tail) {
      const u = queue[head++];
      const du = dist[u];
      if (du * 2 >= best) break;
      forEachNeighbor(g, u, (v) => {
        if (dist[v] === -1) {
          dist[v] = du + 1;
          parent[v] = u;
          queue[tail++] = v;
        } else if (parent[u] !== v) {
          const cycleLen = du + dist[v] + 1;
          if (cycleLen < best) best = cycleLen;
        }
      });
    }
    if (best === 3) return 3;
  }
  return best;
}

/**
 * Exact diameter, radius, and Wiener index via all-pairs BFS.
 */
function computeDistanceStats(g) {
  const n = g.n;
  if (n <= 1) {
    return { radius: 0, diameter: 0, wienerIndex: 0 };
  }
  const dist = new Int32Array(n);
  const queue = new Int32Array(n);
  let radius = Infinity;
  let diameter = 0;
  let distSum = 0;

  for (let s = 0; s < n; s++) {
    dist.fill(-1);
    let head = 0;
    let tail = 0;
    dist[s] = 0;
    queue[tail++] = s;
    let ecc = 0;

    while (head < tail) {
      const u = queue[head++];
      const du = dist[u];
      forEachNeighbor(g, u, (v) => {
        if (dist[v] === -1) {
          const nd = du + 1;
          dist[v] = nd;
          distSum += nd;
          if (nd > ecc) ecc = nd;
          queue[tail++] = v;
        }
      });
    }

    if (tail < n) {
      return { radius: Infinity, diameter: Infinity, wienerIndex: Infinity };
    }
    if (ecc < radius) radius = ecc;
    if (ecc > diameter) diameter = ecc;
  }

  return { radius, diameter, wienerIndex: distSum / 2 };
}

/**
 * Iterative Tarjan's O(n + m) algorithm for bridges and articulation points.
 */
function computeBridgesAndArticulations(g) {
  const n = g.n;
  if (n <= 1) return { bridges: [], bridgeCount: 0, articulationPoints: [] };

  const nbrLists = Array.from({ length: n }, (_, u) => neighbors(g, u));
  const disc = new Int32Array(n);
  const low = new Int32Array(n);
  const parent = new Int32Array(n);
  const nextIdx = new Int32Array(n);
  const isAP = new Uint8Array(n);
  parent.fill(-1);

  const bridges = [];
  let timer = 0;

  for (let root = 0; root < n; root++) {
    if (disc[root] !== 0) continue;
    disc[root] = low[root] = ++timer;
    let rootChildren = 0;
    const stack = [root];

    while (stack.length > 0) {
      const u = stack[stack.length - 1];
      const list = nbrLists[u];
      if (nextIdx[u] < list.length) {
        const v = list[nextIdx[u]++];
        if (disc[v] === 0) {
          parent[v] = u;
          if (u === root) rootChildren++;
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
          if (low[u] > disc[p]) {
            bridges.push(p < u ? [p, u] : [u, p]);
          }
          if (p !== root && low[u] >= disc[p]) {
            isAP[p] = 1;
          }
        }
      }
    }

    if (rootChildren >= 2) isAP[root] = 1;
  }

  bridges.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const articulationPoints = [];
  for (let u = 0; u < n; u++) {
    if (isAP[u]) articulationPoints.push(u);
  }

  return { bridges, bridgeCount: bridges.length, articulationPoints };
}

/**
 * Exact degeneracy (k-core number) via O(n + m) bucket peeling.
 */
function computeDegeneracy(g, degs) {
  const n = g.n;
  if (n === 0) return 0;
  const deg = degs.slice();
  let maxD = 0;
  for (let i = 0; i < n; i++) if (deg[i] > maxD) maxD = deg[i];
  const buckets = Array.from({ length: maxD + 1 }, () => []);
  for (let u = 0; u < n; u++) buckets[deg[u]].push(u);
  const removed = new Uint8Array(n);
  let curMin = 0;
  let degen = 0;
  let remaining = n;

  while (remaining > 0) {
    while (curMin <= maxD && buckets[curMin].length === 0) curMin++;
    if (curMin > maxD) break;
    const u = buckets[curMin].pop();
    if (removed[u] || deg[u] !== curMin) continue;
    removed[u] = 1;
    remaining--;
    if (curMin > degen) degen = curMin;
    forEachNeighbor(g, u, (v) => {
      if (!removed[v]) {
        deg[v]--;
        const nd = deg[v];
        buckets[nd].push(v);
        if (nd < curMin) curMin = nd;
      }
    });
  }
  return degen;
}

/**
 * DSATUR greedy vertex coloring (strong upper bound on chromatic number).
 */
function computeDsatur(g, degs) {
  const n = g.n;
  const colors = new Int32Array(n);
  colors.fill(-1);
  if (n === 0) return { chromaticUpperBound: 0, chromaticColors: [] };

  const nbrColors = Array.from({ length: n }, () => new Set());
  let maxColor = -1;

  for (let step = 0; step < n; step++) {
    let pick = -1;
    let bestSat = -1;
    let bestDeg = -1;
    for (let u = 0; u < n; u++) {
      if (colors[u] !== -1) continue;
      const sat = nbrColors[u].size;
      const d = degs[u];
      if (sat > bestSat || (sat === bestSat && d > bestDeg)) {
        bestSat = sat;
        bestDeg = d;
        pick = u;
      }
    }
    const used = nbrColors[pick];
    let c = 0;
    while (used.has(c)) c++;
    colors[pick] = c;
    if (c > maxColor) maxColor = c;
    forEachNeighbor(g, pick, (v) => {
      if (colors[v] === -1) nbrColors[v].add(c);
    });
  }

  return { chromaticUpperBound: maxColor + 1, chromaticColors: Array.from(colors) };
}

/**
 * Fast clique heuristic lower bound on chromatic number.
 */
function computeChromaticLowerBound(g, degs, m, bipartite) {
  const n = g.n;
  if (n === 0) return 0;
  if (m === 0) return 1;
  if (bipartite) return 2;

  let best = 3; // non-bipartite graph contains an odd cycle => chi >= 3
  // Greedy max-clique starting from each high-degree vertex
  const order = Array.from({ length: n }, (_, i) => i).sort((a, b) => degs[b] - degs[a]);
  const limit = Math.min(n, 24);
  for (let i = 0; i < limit; i++) {
    const start = order[i];
    if (degs[start] + 1 <= best) break;
    const clique = [start];
    let clo = g.adj[2 * start];
    let chi = g.adj[2 * start + 1];
    while ((clo | chi) !== 0) {
      // Pick candidate in common neighborhood with largest degree
      let pick = -1;
      let pickDeg = -1;
      let tl = clo;
      while (tl !== 0) {
        const v = ctz32(tl);
        tl &= tl - 1;
        if (degs[v] > pickDeg) {
          pickDeg = degs[v];
          pick = v;
        }
      }
      let th = chi;
      while (th !== 0) {
        const v = 32 + ctz32(th);
        th &= th - 1;
        if (degs[v] > pickDeg) {
          pickDeg = degs[v];
          pick = v;
        }
      }
      if (pick === -1) break;
      clique.push(pick);
      clo &= g.adj[2 * pick];
      chi &= g.adj[2 * pick + 1];
    }
    if (clique.length > best) best = clique.length;
  }
  return best;
}

/**
 * Invariants that take near-linear time, for graphs whose other properties are computed by the
 * WASM engine. Has the shape of `computeInvariants` with the remaining fields left undefined.
 */
export function computeBasicInvariants(g) {
  const n = g.n;
  const degs = degrees(g);
  let degSum = 0;
  let delta = n === 0 ? 0 : Infinity;
  let Delta = 0;
  let zagrebM1 = 0;
  for (let u = 0; u < n; u++) {
    const d = degs[u];
    degSum += d;
    if (d < delta) delta = d;
    if (d > Delta) Delta = d;
    zagrebM1 += d * d;
  }
  const m = degSum >>> 1;
  const density = n <= 1 ? 0 : (2 * m) / (n * (n - 1));
  const avgDegree = n === 0 ? 0 : degSum / n;
  const regular = n === 0 ? true : delta === Delta;
  const regularity = regular && n > 0 ? delta : null;
  const sortedDegs = degs.slice().sort((a, b) => b - a);

  let zagrebM2 = 0;
  for (let u = 0; u < n; u++) {
    const du = degs[u];
    forEachNeighbor(g, u, (v) => {
      if (v > u) zagrebM2 += du * degs[v];
    });
  }

  const {
    components,
    componentCount,
    connected,
    bipartite,
    bipartition,
    colorClasses,
  } = computeComponentsAndBipartition(g);

  const { bridges, bridgeCount, articulationPoints } = computeBridgesAndArticulations(g);

  return {
    n,
    m,
    density,
    degrees: degs,
    degreeSequence: sortedDegs,
    delta,
    Delta,
    avgDegree,
    regular,
    regularity,
    connected,
    componentCount,
    components,
    bipartite,
    bipartition,
    colorClasses,
    bridges,
    bridgeCount,
    articulationPoints,
    bridgeless: bridgeCount === 0,
    isTree: n >= 1 && connected && m === n - 1,
    isForest: m + componentCount === n,
    eulerCharacteristic: n - m,
    cyclomaticNumber: m - n + componentCount,
    zagrebM1,
    zagrebM2,
    graph6: encodeGraph6(g),
  };
}

/**
 * Compute comprehensive exact graph invariants for `g` (at most MAX_JS_N vertices).
 */
export function computeInvariants(g) {
  const basic = computeBasicInvariants(g);
  const { n, m, degrees: degs, bipartite } = basic;
  const triangles = countTriangles(g);
  const girth = computeGirth(g);
  const { radius, diameter, wienerIndex } = computeDistanceStats(g);
  const degeneracy = computeDegeneracy(g, degs);
  const { chromaticUpperBound, chromaticColors } = computeDsatur(g, degs);
  const chromaticLowerBound = computeChromaticLowerBound(g, degs, m, bipartite);

  const adjSpec = adjacencySpectrum(g);
  const lapSpec = laplacianSpectrum(g);
  const spectralRadius = adjSpec.length > 0 ? adjSpec[0] : 0;
  const spectralGap = adjSpec.length >= 2 ? adjSpec[0] - adjSpec[1] : 0;
  const algebraicConnectivity = lapSpec.length >= 2 ? lapSpec[1] : 0;

  let graphEnergy = 0;
  let estradaIndex = 0;
  for (let i = 0; i < adjSpec.length; i++) {
    graphEnergy += Math.abs(adjSpec[i]);
    estradaIndex += Math.exp(adjSpec[i]);
  }

  const mantelBound = Math.floor((n * n) / 4);
  const mantelMargin = mantelBound - m;
  const eulerPlanarBound = n >= 3 ? 3 * n - 6 : (n * (n - 1)) / 2;
  const eulerPlanarMargin = eulerPlanarBound - m;

  return {
    ...basic,
    triangles,
    girth,
    diameter,
    radius,
    wienerIndex,
    degeneracy,
    chromaticLowerBound,
    chromaticUpperBound,
    chromaticColors,
    adjacencySpectrum: adjSpec,
    laplacianSpectrum: lapSpec,
    algebraicConnectivity,
    spectralGap,
    spectralRadius,
    graphEnergy,
    estradaIndex,
    mantelBound,
    mantelMargin,
    eulerPlanarBound,
    eulerPlanarMargin,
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

/**
 * Curated specimen catalog for instant exploration in the UI.
 */
export const SPECIMENS = [
  {
    id: "petersen",
    name: "Petersen",
    family: "Cage / Snark",
    tagline: "3-regular, girth 5, diameter 2 — the classic counterexample",
    defaultParams: {},
    summary: "n=10 · m=15 · 3-reg · g=5 · diam=2",
  },
  {
    id: "heawood",
    name: "Heawood",
    family: "Cage / Bipartite",
    tagline: "Smallest (3,6)-cage; incidence graph of the Fano plane",
    defaultParams: {},
    summary: "n=14 · m=21 · 3-reg · bip · g=6",
  },
  {
    id: "complete",
    name: "Complete K₆",
    family: "Complete",
    tagline: "Every distinct pair of vertices connected",
    defaultParams: { n: 6 },
    summary: "n=6 · m=15 · 5-reg · χ=6",
  },
  {
    id: "cycle",
    name: "Cycle C₈",
    family: "Cycle",
    tagline: "Connected 2-regular bipartite ring",
    defaultParams: { n: 8 },
    summary: "n=8 · m=8 · 2-reg · bip · g=8",
  },
  {
    id: "path",
    name: "Path P₆",
    family: "Tree",
    tagline: "Simple path with 5 bridges and diameter 5",
    defaultParams: { n: 6 },
    summary: "n=6 · m=5 · tree · diam=5",
  },
  {
    id: "complete_bipartite",
    name: "Complete Bipartite K₃,₃",
    family: "Bipartite",
    tagline: "Non-planar 3-regular utility graph",
    defaultParams: { a: 3, b: 3 },
    summary: "n=6 · m=9 · 3-reg · bip · g=4",
  },
  {
    id: "hypercube",
    name: "Hypercube Q₃",
    family: "Hypercube",
    tagline: "3-dimensional cube skeleton (8 vertices, 12 edges)",
    defaultParams: { d: 3 },
    summary: "n=8 · m=12 · 3-reg · bip · g=4",
  },
  {
    id: "prism",
    name: "Prism Y₅",
    family: "Prism",
    tagline: "Pentagonal prism C₅ □ K₂ (planar, 3-regular)",
    defaultParams: { n: 5 },
    summary: "n=10 · m=15 · 3-reg · g=4",
  },
  {
    id: "wheel",
    name: "Wheel W₆",
    family: "Wheel",
    tagline: "Central hub joined to a 5-cycle rim",
    defaultParams: { n: 6 },
    summary: "n=6 · m=10 · diam=2 · g=3",
  },
  {
    id: "circulant",
    name: "Circulant C₁₀(1,3)",
    family: "Circulant",
    tagline: "Vertex-transitive 4-regular circulant graph",
    defaultParams: { n: 10, jumps: [1, 3] },
    summary: "n=10 · m=20 · 4-reg",
  },
  {
    id: "regular_bipartite",
    name: "Regular Bipartite (8,3)",
    family: "Bipartite",
    tagline: "3-regular bipartite graph on 4+4 vertices",
    defaultParams: { n: 8, k: 3 },
    summary: "n=8 · m=12 · 3-reg · bip",
  },
  {
    id: "havel_hakimi",
    name: "Havel-Hakimi [3,3,3,3,2,2]",
    family: "Degree Seq",
    tagline: "Constructed directly from a graphical degree sequence",
    defaultParams: { degrees: [3, 3, 3, 3, 2, 2] },
    summary: "n=6 · m=8",
  },
  {
    id: "random_regular",
    name: "Random 3-Regular (n=10)",
    family: "Random",
    tagline: "2-switch Markov chain sample of a cubic graph",
    defaultParams: { n: 10, k: 3, seed: 42 },
    summary: "n=10 · m=15 · 3-reg",
  },
  {
    id: "erdos_renyi",
    name: "Erdős–Rényi G(12, 0.3)",
    family: "Random",
    tagline: "Independent edge sampling with p = 0.3",
    defaultParams: { n: 12, p: 0.3, seed: 2026 },
    summary: "n=12 · p=0.30",
  },
];

/**
 * Construct a graph by family name and parameter object.
 */
export function buildGraph(kind, params = {}) {
  switch (kind) {
    case "petersen": {
      const g = createGraph(10);
      for (let i = 0; i < 5; i++) {
        addEdge(g, i, (i + 1) % 5);
        addEdge(g, 5 + i, 5 + ((i + 2) % 5));
        addEdge(g, i, 5 + i);
      }
      return g;
    }

    case "heawood": {
      const g = createGraph(14);
      for (let i = 0; i < 14; i++) {
        addEdge(g, i, (i + 1) % 14);
      }
      for (let i = 0; i < 14; i += 2) {
        addEdge(g, i, (i + 5) % 14);
      }
      return g;
    }

    case "complete": {
      const n = Math.max(0, Math.min(MAX_N, Math.trunc(params.n ?? 6)));
      const g = createGraph(n);
      for (let u = 0; u < n; u++) {
        for (let v = u + 1; v < n; v++) addEdge(g, u, v);
      }
      return g;
    }

    case "cycle": {
      const n = Math.max(3, Math.min(MAX_N, Math.trunc(params.n ?? 8)));
      const g = createGraph(n);
      for (let u = 0; u < n; u++) addEdge(g, u, (u + 1) % n);
      return g;
    }

    case "path": {
      const n = Math.max(1, Math.min(MAX_N, Math.trunc(params.n ?? 6)));
      const g = createGraph(n);
      for (let u = 0; u < n - 1; u++) addEdge(g, u, u + 1);
      return g;
    }

    case "complete_bipartite": {
      const a = Math.max(1, Math.trunc(params.a ?? 3));
      const b = Math.max(1, Math.trunc(params.b ?? 3));
      if (a + b > MAX_N) throw new RangeError(`K_{${a},${b}} exceeds MAX_N=${MAX_N}`);
      const g = createGraph(a + b);
      for (let u = 0; u < a; u++) {
        for (let v = 0; v < b; v++) addEdge(g, u, a + v);
      }
      return g;
    }

    case "hypercube": {
      const d = Math.max(0, Math.min(6, Math.trunc(params.d ?? 3)));
      const n = 1 << d;
      const g = createGraph(n);
      for (let u = 0; u < n; u++) {
        for (let bit = 0; bit < d; bit++) {
          const v = u ^ (1 << bit);
          if (v > u) addEdge(g, u, v);
        }
      }
      return g;
    }

    case "prism": {
      const k = Math.max(3, Math.min(Math.floor(MAX_N / 2), Math.trunc(params.n ?? 5)));
      const g = createGraph(2 * k);
      for (let i = 0; i < k; i++) {
        addEdge(g, i, (i + 1) % k);
        addEdge(g, k + i, k + ((i + 1) % k));
        addEdge(g, i, k + i);
      }
      return g;
    }

    case "wheel": {
      const n = Math.max(4, Math.min(MAX_N, Math.trunc(params.n ?? 6)));
      const g = createGraph(n);
      const rim = n - 1;
      for (let i = 0; i < rim; i++) {
        addEdge(g, i, (i + 1) % rim);
        addEdge(g, rim, i);
      }
      return g;
    }

    case "circulant": {
      const n = Math.max(1, Math.min(MAX_N, Math.trunc(params.n ?? 10)));
      const jumps = Array.isArray(params.jumps) ? params.jumps : [1, 3];
      const g = createGraph(n);
      for (let u = 0; u < n; u++) {
        for (const jRaw of jumps) {
          const j = Math.abs(Math.trunc(jRaw)) % n;
          if (j === 0) continue;
          addEdge(g, u, (u + j) % n);
        }
      }
      return g;
    }

    case "regular_bipartite": {
      const n = Math.trunc(params.n ?? 8);
      const k = Math.trunc(params.k ?? 3);
      const g = regularBipartite(n, k);
      if (!g) throw new Error(`Invalid regular bipartite parameters (n=${n}, k=${k})`);
      return g;
    }

    case "havel_hakimi": {
      const seq = params.degrees ?? [3, 3, 3, 3, 2, 2];
      const g = havelHakimi(seq);
      if (!g) throw new Error(`Degree sequence [${seq.join(", ")}] is not graphical`);
      return g;
    }

    case "random_regular": {
      const n = Math.trunc(params.n ?? 10);
      const k = Math.trunc(params.k ?? 3);
      const seed = params.seed ?? 42;
      const g = randomRegular(n, k, seed);
      if (!g) throw new Error(`Invalid random regular parameters (n=${n}, k=${k})`);
      return g;
    }

    case "erdos_renyi": {
      const n = Math.max(0, Math.min(MAX_N, Math.trunc(params.n ?? 12)));
      const p = Math.max(0, Math.min(1, Number(params.p ?? 0.3)));
      const rng = createRng(params.seed ?? 2026);
      const g = createGraph(n);
      for (let u = 0; u < n; u++) {
        for (let v = u + 1; v < n; v++) {
          if (rng.next() < p) addEdge(g, u, v);
        }
      }
      return g;
    }

    default:
      throw new Error(`Unknown graph builder kind: "${kind}"`);
  }
}

// ---------------------------------------------------------------------------
// 6. Declarative constraint evaluator & simulated annealing synthesizer
// ---------------------------------------------------------------------------

/**
 * Normalize loose constraint keys into canonical spec fields.
 */
function normalizeConstraints(spec = {}) {
  const k =
    typeof spec.k === "number"
      ? Math.trunc(spec.k)
      : typeof spec.regular === "number"
      ? Math.trunc(spec.regular)
      : null;
  const requireRegular = spec.regular === true || k !== null;
  const edges =
    spec.edges != null
      ? Math.trunc(spec.edges)
      : spec.m != null
      ? Math.trunc(spec.m)
      : null;
  const maxDeg =
    spec.max_deg != null
      ? Math.trunc(spec.max_deg)
      : spec.max_degree != null
      ? Math.trunc(spec.max_degree)
      : null;
  const minDeg =
    spec.min_deg != null
      ? Math.trunc(spec.min_deg)
      : spec.min_degree != null
      ? Math.trunc(spec.min_degree)
      : null;

  return {
    n: spec.n != null ? Math.trunc(spec.n) : null,
    requireRegular,
    k,
    edges,
    bipartite: Boolean(spec.bipartite),
    triangle_free: Boolean(spec.triangle_free),
    connected: Boolean(spec.connected),
    bridgeless: Boolean(spec.bridgeless),
    girth_min: spec.girth_min != null ? Math.trunc(spec.girth_min) : null,
    diameter_max: spec.diameter_max != null ? Math.trunc(spec.diameter_max) : null,
    diameter_eq: spec.diameter_eq != null ? Math.trunc(spec.diameter_eq) : null,
    max_deg: maxDeg,
    min_deg: minDeg,
    degree_seq: Array.isArray(spec.degree_seq) ? spec.degree_seq.map(Math.trunc) : null,
  };
}

/**
 * Evaluate how well graph `g` satisfies a declarative constraint object.
 * Returns `{ satisfied, energy, checks }`.
 *
 * Supported constraints:
 * `n`, `regular` (boolean or k), `k`, `edges` (`m`), `bipartite`, `triangle_free`,
 * `connected`, `bridgeless`, `girth_min`, `diameter_max`, `diameter_eq`,
 * `max_deg` (`max_degree`), `min_deg` (`min_degree`), `degree_seq`.
 *
 * A check on an invariant that `inv` leaves undefined has `ok: null`.
 */
export function evaluateConstraints(g, constraints = {}, inv = computeInvariants(g)) {
  const c = normalizeConstraints(constraints);
  const checks = [];
  let energy = 0;

  const pushCheck = (name, label, ok, actual, target, penalty = 0) => {
    if (actual === undefined) {
      checks.push({ name, label, ok: null, actual: "?", target, penalty: 0 });
      return;
    }
    checks.push({ name, label, ok, actual, target, penalty: ok ? 0 : penalty });
    if (!ok) energy += penalty;
  };

  if (c.n !== null) {
    const diff = Math.abs(inv.n - c.n);
    pushCheck("n", "Vertices (n)", diff === 0, inv.n, c.n, diff * 1000);
  }

  if (c.degree_seq !== null) {
    const want = c.degree_seq.slice().sort((a, b) => b - a);
    let diff = Math.abs(inv.degreeSequence.length - want.length) * 10;
    const len = Math.min(inv.degreeSequence.length, want.length);
    for (let i = 0; i < len; i++) {
      diff += Math.abs(inv.degreeSequence[i] - want[i]);
    }
    pushCheck(
      "degree_seq",
      "Degree sequence",
      diff === 0,
      `[${inv.degreeSequence.join(",")}]`,
      `[${want.join(",")}]`,
      diff * 50
    );
  }

  if (c.requireRegular) {
    if (c.k !== null) {
      let dev = 0;
      for (let u = 0; u < inv.n; u++) dev += Math.abs(inv.degrees[u] - c.k);
      pushCheck(
        "regular",
        `${c.k}-regular`,
        dev === 0,
        inv.regular ? `${inv.regularity}-regular` : `deg ${inv.delta}..${inv.Delta}`,
        `${c.k}-regular`,
        dev * 30
      );
    } else {
      const span = inv.Delta - inv.delta;
      pushCheck(
        "regular",
        "Regular",
        inv.regular,
        inv.regular ? `${inv.regularity}-regular` : `deg ${inv.delta}..${inv.Delta}`,
        "regular",
        span * 25
      );
    }
  }

  if (c.edges !== null) {
    const diff = Math.abs(inv.m - c.edges);
    pushCheck("edges", "Edges (m)", diff === 0, inv.m, c.edges, diff * 25);
  }

  if (c.min_deg !== null) {
    let pen = 0;
    for (let u = 0; u < inv.n; u++) {
      if (inv.degrees[u] < c.min_deg) pen += c.min_deg - inv.degrees[u];
    }
    pushCheck("min_deg", `δ ≥ ${c.min_deg}`, inv.delta >= c.min_deg, inv.delta, `≥ ${c.min_deg}`, pen * 20);
  }

  if (c.max_deg !== null) {
    let pen = 0;
    for (let u = 0; u < inv.n; u++) {
      if (inv.degrees[u] > c.max_deg) pen += inv.degrees[u] - c.max_deg;
    }
    pushCheck("max_deg", `Δ ≤ ${c.max_deg}`, inv.Delta <= c.max_deg, inv.Delta, `≤ ${c.max_deg}`, pen * 20);
  }

  if (c.connected) {
    const pen = Math.max(0, inv.componentCount - 1) * 40;
    pushCheck(
      "connected",
      "Connected",
      inv.connected,
      inv.connected ? "connected" : `${inv.componentCount} comps`,
      "connected",
      pen
    );
  }

  if (c.bridgeless) {
    pushCheck(
      "bridgeless",
      "Bridgeless",
      inv.bridgeless,
      inv.bridgeless ? "0 bridges" : `${inv.bridgeCount} bridges`,
      "0 bridges",
      inv.bridgeCount * 18
    );
  }

  if (c.bipartite) {
    const oddCyclePenalty = inv.bipartite ? 0 : Math.max(12, (inv.triangles ?? 0) * 10 + 12);
    pushCheck(
      "bipartite",
      "Bipartite",
      inv.bipartite,
      inv.bipartite ? "bipartite" : "odd cycle",
      "bipartite",
      oddCyclePenalty
    );
  }

  if (c.triangle_free) {
    pushCheck(
      "triangle_free",
      "Triangle-free",
      inv.triangles === 0,
      inv.triangles === undefined ? undefined : `${inv.triangles} triangles`,
      "0 triangles",
      inv.triangles * 12
    );
  }

  if (c.girth_min !== null) {
    const ok = inv.girth >= c.girth_min;
    let pen = 0;
    if (!ok) {
      // Penalize triangles heavily and girth deficit linearly
      pen = (c.girth_min - inv.girth) * 20;
      if (c.girth_min >= 4) pen += inv.triangles * 8;
    }
    pushCheck(
      "girth_min",
      `Girth ≥ ${c.girth_min}`,
      ok,
      inv.girth === Infinity ? "∞" : inv.girth,
      `≥ ${c.girth_min}`,
      pen
    );
  }

  if (c.diameter_max !== null) {
    const ok = inv.diameter <= c.diameter_max;
    const pen = !ok
      ? Number.isFinite(inv.diameter)
        ? (inv.diameter - c.diameter_max) * 16
        : 60 + Math.max(0, inv.componentCount - 1) * 30
      : 0;
    pushCheck(
      "diameter_max",
      `Diameter ≤ ${c.diameter_max}`,
      ok,
      inv.diameter === Infinity ? "∞" : inv.diameter,
      `≤ ${c.diameter_max}`,
      pen
    );
  }

  if (c.diameter_eq !== null) {
    const ok = inv.diameter === c.diameter_eq;
    const pen = !ok
      ? Number.isFinite(inv.diameter)
        ? Math.abs(inv.diameter - c.diameter_eq) * 18
        : 60 + Math.max(0, inv.componentCount - 1) * 30
      : 0;
    pushCheck(
      "diameter_eq",
      `Diameter = ${c.diameter_eq}`,
      ok,
      inv.diameter === Infinity ? "∞" : inv.diameter,
      `= ${c.diameter_eq}`,
      pen
    );
  }

  return {
    satisfied: energy === 0 && checks.every((chk) => chk.ok !== null),
    energy,
    checks,
  };
}

/**
 * Fast lightweight energy function for high-frequency simulated annealing steps.
 */
function fastEnergy(g, c) {
  let e = 0;
  const n = g.n;
  const degs = degrees(g);
  let m = 0;
  for (let u = 0; u < n; u++) m += degs[u];
  m >>>= 1;

  let hasConn = false;
  let compCount = 1;
  let isBip = true;

  if (c.connected || c.bipartite || c.diameter_max !== null || c.diameter_eq !== null) {
    const res = computeComponentsAndBipartition(g);
    hasConn = res.connected;
    compCount = res.componentCount;
    isBip = res.bipartite;
  }

  if (c.requireRegular) {
    if (c.k !== null) {
      let dev = 0;
      for (let u = 0; u < n; u++) dev += Math.abs(degs[u] - c.k);
      e += dev * 30;
    } else {
      let mn = Infinity;
      let mx = 0;
      for (let u = 0; u < n; u++) {
        if (degs[u] < mn) mn = degs[u];
        if (degs[u] > mx) mx = degs[u];
      }
      e += (mx - mn) * 25;
    }
  }

  if (c.edges !== null) e += Math.abs(m - c.edges) * 25;
  if (c.min_deg !== null) {
    for (let u = 0; u < n; u++) if (degs[u] < c.min_deg) e += (c.min_deg - degs[u]) * 20;
  }
  if (c.max_deg !== null) {
    for (let u = 0; u < n; u++) if (degs[u] > c.max_deg) e += (degs[u] - c.max_deg) * 20;
  }
  if (c.connected && !hasConn) e += Math.max(0, compCount - 1) * 40;
  if (c.bridgeless) {
    const { bridgeCount } = computeBridgesAndArticulations(g);
    e += bridgeCount * 18;
  }

  let tris = -1;
  const getTris = () => {
    if (tris === -1) tris = countTriangles(g);
    return tris;
  };

  if (c.bipartite && !isBip) {
    e += 12 + getTris() * 10;
  }
  if (c.triangle_free) {
    const t = getTris();
    if (t > 0) e += t * 12;
  }
  if (c.girth_min !== null) {
    const girth = computeGirth(g);
    if (girth < c.girth_min) {
      e += (c.girth_min - girth) * 20;
      if (c.girth_min >= 4) e += getTris() * 8;
    }
  }
  if (c.diameter_max !== null || c.diameter_eq !== null) {
    if (!hasConn) {
      e += 60 + Math.max(0, compCount - 1) * 30;
    } else {
      const { diameter } = computeDistanceStats(g);
      if (c.diameter_max !== null && diameter > c.diameter_max) {
        e += (diameter - c.diameter_max) * 16;
      }
      if (c.diameter_eq !== null && diameter !== c.diameter_eq) {
        e += Math.abs(diameter - c.diameter_eq) * 18;
      }
    }
  }

  return e;
}

/**
 * Seed a starting graph tailored to normalized constraint spec `c`.
 */
function seedForConstraints(c, rng) {
  const n = Math.max(2, Math.min(MAX_JS_N, c.n ?? (c.degree_seq ? c.degree_seq.length : 10)));

  if (c.degree_seq && c.degree_seq.length === n) {
    const g = havelHakimi(c.degree_seq);
    if (g) return g;
  }

  if (c.requireRegular && c.k !== null) {
    const k = c.k;
    if (c.bipartite) {
      const rb = regularBipartite(n, k);
      if (rb) return rb;
    }
    const rc = regularCirculant(n, k);
    if (rc) return rc;
    // Fallback to Havel-Hakimi if exact sequence requested
    const hh = havelHakimi(new Array(n).fill(k));
    if (hh) return hh;
  }

  // General seed: start with random spanning tree if connected is helpful
  const g = createGraph(n);
  const perm = shuffleArray(
    Array.from({ length: n }, (_, i) => i),
    rng
  );
  const targetM =
    c.edges !== null
      ? Math.max(0, Math.min((n * (n - 1)) / 2, c.edges))
      : c.requireRegular && c.k !== null
      ? Math.floor((n * c.k) / 2)
      : Math.min((n * (n - 1)) / 2, Math.max(n - 1, Math.round(n * 1.5)));

  if (c.connected && targetM >= n - 1) {
    if (c.bipartite) {
      const half = Math.floor(n / 2);
      const left = shuffleArray(Array.from({ length: half }, (_, i) => i), rng);
      const right = shuffleArray(Array.from({ length: n - half }, (_, i) => half + i), rng);
      let prev = left[0];
      for (let i = 0; i < Math.min(left.length, right.length); i++) {
        if (i > 0) addEdge(g, prev, left[i]);
        addEdge(g, left[i], right[i]);
        prev = right[i];
      }
      if (right.length > left.length) addEdge(g, left[left.length - 1], right[right.length - 1]);
    } else {
      for (let i = 1; i < n; i++) {
        const u = perm[rng.int(i)];
        addEdge(g, u, perm[i]);
      }
    }
  }

  let curM = edgeCount(g);
  let attempts = 0;
  const maxAttempts = targetM * 12 + 64;
  while (curM < targetM && attempts < maxAttempts) {
    attempts++;
    const u = rng.int(n);
    const v = rng.int(n);
    if (u === v || hasEdge(g, u, v)) continue;
    if (c.bipartite && (u < n / 2) === (v < n / 2)) continue;
    if (addEdge(g, u, v)) curM++;
  }
  return g;
}

/**
 * Create a non-blocking simulated annealing synthesizer for constraint spec `spec`.
 * Advance it smoothly across frames with `stepSynthesizer(state, maxSteps)`.
 */
export function createSynthesizer(spec = {}) {
  const c = normalizeConstraints(spec);
  const seed = spec.seed ?? (Date.now() & 0xffffffff);
  const rng = createRng(seed);
  const graph = seedForConstraints(c, rng);
  const energy = fastEnergy(graph, c);
  const fixedDegree =
    (c.degree_seq !== null && c.degree_seq.length === graph.n) ||
    (c.requireRegular && c.k !== null && (graph.n * c.k) % 2 === 0 && c.k < graph.n);

  return {
    spec: { ...spec },
    normalized: c,
    rng,
    graph,
    bestGraph: cloneGraph(graph),
    energy,
    bestEnergy: energy,
    fixedDegree,
    fixedEdges: c.edges !== null,
    steps: 0,
    accepted: 0,
    temperature: 8.0,
    done: energy === 0,
    maxStepsTotal: spec.maxSteps ?? 12000,
    stagnation: 0,
  };
}

/**
 * Run up to `maxSteps` annealing moves on synthesizer `state`.
 * Mutates `state` in place and returns a snapshot suitable for UI updates.
 */
export function stepSynthesizer(state, maxSteps = 200) {
  const c = state.normalized;
  const g = state.graph;
  const n = g.n;
  const rng = state.rng;

  if (!state.done && n >= 2) {
    let edges = edgeList(g);
    const cooling = 0.9985;

    for (let s = 0; s < maxSteps; s++) {
      if (state.bestEnergy === 0) {
        state.done = true;
        break;
      }
      if (state.steps >= state.maxStepsTotal) {
        state.done = true;
        break;
      }
      state.steps++;

      // Occasional reheat if stuck on a plateau
      if (state.stagnation > 900) {
        state.temperature = Math.max(state.temperature, 5.0);
        state.stagnation = 0;
        // Scramble a few random 2-switches to escape local minimum
        if (edges.length >= 2) {
          for (let k = 0; k < 6; k++) {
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
          state.energy = fastEnergy(g, c);
        }
      }

      const temp = Math.max(0.08, state.temperature);
      state.temperature = temp * cooling;

      let moveType = "switch";
      let u, v, x, y, i, j;

      if (state.fixedDegree) {
        if (edges.length < 2) break;
        i = rng.int(edges.length);
        j = rng.int(edges.length - 1);
        if (j >= i) j++;
        [u, v] = edges[i];
        const [x0, y0] = edges[j];
        [x, y] = rng.next() < 0.5 ? [x0, y0] : [y0, x0];
        if (!twoSwitch(g, u, v, x, y)) continue;
        moveType = "switch";
      } else if (state.fixedEdges) {
        if (edges.length === 0) break;
        if (rng.next() < 0.5 && edges.length >= 2) {
          i = rng.int(edges.length);
          j = rng.int(edges.length - 1);
          if (j >= i) j++;
          [u, v] = edges[i];
          const [x0, y0] = edges[j];
          [x, y] = rng.next() < 0.5 ? [x0, y0] : [y0, x0];
          if (!twoSwitch(g, u, v, x, y)) continue;
          moveType = "switch";
        } else {
          i = rng.int(edges.length);
          [u, v] = edges[i];
          x = rng.int(n);
          y = rng.int(n);
          if (x === y || hasEdge(g, x, y)) continue;
          removeEdge(g, u, v);
          addEdge(g, x, y);
          moveType = "relocate";
        }
      } else {
        const r = rng.next();
        if (r < 0.65 && edges.length >= 2) {
          i = rng.int(edges.length);
          j = rng.int(edges.length - 1);
          if (j >= i) j++;
          [u, v] = edges[i];
          const [x0, y0] = edges[j];
          [x, y] = rng.next() < 0.5 ? [x0, y0] : [y0, x0];
          if (!twoSwitch(g, u, v, x, y)) continue;
          moveType = "switch";
        } else if (r < 0.85) {
          // Flip a single random pair
          u = rng.int(n);
          v = rng.int(n);
          if (u === v) continue;
          const added = toggleEdge(g, u, v);
          moveType = added ? "add" : "remove";
        } else {
          // Replace one edge with a random non-edge
          if (edges.length === 0) continue;
          i = rng.int(edges.length);
          [u, v] = edges[i];
          x = rng.int(n);
          y = rng.int(n);
          if (x === y || hasEdge(g, x, y)) continue;
          removeEdge(g, u, v);
          addEdge(g, x, y);
          moveType = "relocate";
        }
      }

      const nextEnergy = fastEnergy(g, c);
      const delta = nextEnergy - state.energy;
      const accept = delta <= 0 || rng.next() < Math.exp(-delta / temp);

      if (accept) {
        state.energy = nextEnergy;
        state.accepted++;
        if (moveType === "switch") {
          edges[i] = [u, y];
          edges[j] = [x, v];
        } else if (moveType === "add") {
          edges.push(u < v ? [u, v] : [v, u]);
        } else if (moveType === "remove") {
          const a = Math.min(u, v);
          const b = Math.max(u, v);
          const idx = edges.findIndex(([eu, ev]) => eu === a && ev === b);
          if (idx !== -1) edges.splice(idx, 1);
        } else if (moveType === "relocate") {
          edges[i] = x < y ? [x, y] : [y, x];
        }

        if (nextEnergy < state.bestEnergy) {
          state.bestEnergy = nextEnergy;
          state.bestGraph = cloneGraph(g);
          state.stagnation = 0;
          if (nextEnergy === 0) {
            state.done = true;
            break;
          }
        } else {
          state.stagnation++;
        }
      } else {
        // Revert rejected move
        if (moveType === "switch") {
          twoSwitch(g, u, y, x, v);
        } else if (moveType === "add") {
          removeEdge(g, u, v);
        } else if (moveType === "remove") {
          addEdge(g, u, v);
        } else if (moveType === "relocate") {
          removeEdge(g, x, y);
          addEdge(g, u, v);
        }
        state.stagnation++;
      }
    }
  }

  const evalGraph = state.bestEnergy === 0 ? state.bestGraph : state.graph;
  const evaluation = evaluateConstraints(evalGraph, state.spec);

  return {
    graph: cloneGraph(state.bestGraph),
    currentGraph: cloneGraph(state.graph),
    energy: state.energy,
    bestEnergy: state.bestEnergy,
    satisfied: state.bestEnergy === 0,
    steps: state.steps,
    accepted: state.accepted,
    temperature: state.temperature,
    done: state.done,
    evaluation,
  };
}
