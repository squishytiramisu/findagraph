/**
 * findagraph — Spectral, chemical/topological-index, and algebraic/symmetry
 * properties (36 unique properties) ported from `src/props_spectral_chem.rs`.
 *
 * Zero-dependency ES module compatible with `web/engine.js` graphs:
 * `{ n: number, adj: Uint32Array(2 * n) }`.
 *
 * Supports optional `ctx` cache object so evaluating all 36 properties computes
 * each eigendecomposition and all-pairs BFS only once.
 */

import {
  adjacencySpectrum,
  laplacianSpectrum,
  degrees,
  edgeCount,
  edgeList,
  hasEdge,
  degree,
} from "./engine.js";

// ---------------------------------------------------------------------------
// Internal bitset helpers
// ---------------------------------------------------------------------------

function ctz32(x) {
  return 31 - Math.clz32(x & -x);
}

function popcount32(x) {
  x = x - ((x >>> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function forEachNeighbor(g, u, fn) {
  let lo = g.adj[2 * u];
  while (lo !== 0) {
    fn(ctz32(lo));
    lo &= lo - 1;
  }
  let hi = g.adj[2 * u + 1];
  while (hi !== 0) {
    fn(32 + ctz32(hi));
    hi &= hi - 1;
  }
}

function commonNeighbors(g, u, v) {
  return (
    popcount32(g.adj[2 * u] & g.adj[2 * v]) +
    popcount32(g.adj[2 * u + 1] & g.adj[2 * v + 1])
  );
}

// ---------------------------------------------------------------------------
// Lazy context-cached helpers
// ---------------------------------------------------------------------------

function getAdjSpectrum(g, ctx) {
  if (ctx && Array.isArray(ctx.adjSpectrum)) return ctx.adjSpectrum;
  const spec = adjacencySpectrum(g);
  if (ctx) ctx.adjSpectrum = spec;
  return spec;
}

function getLapSpectrum(g, ctx) {
  if (ctx && Array.isArray(ctx.lapSpectrum)) return ctx.lapSpectrum;
  const lap = laplacianSpectrum(g);
  if (ctx) ctx.lapSpectrum = lap;
  return lap;
}

function getDegrees(g, ctx) {
  if (ctx && Array.isArray(ctx.degrees)) return ctx.degrees;
  const deg = degrees(g);
  if (ctx) ctx.degrees = deg;
  return deg;
}

function getEdgeCount(g, ctx) {
  if (ctx && typeof ctx.m === "number") return ctx.m;
  const m = edgeCount(g);
  if (ctx) ctx.m = m;
  return m;
}

function getEdgeList(g, ctx) {
  if (ctx && Array.isArray(ctx.edges)) return ctx.edges;
  const edges = edgeList(g);
  if (ctx) ctx.edges = edges;
  return edges;
}

function getDistMatrix(g, ctx) {
  if (ctx && ctx.distMatrix) return ctx.distMatrix;
  const n = g.n;
  const dist = new Int32Array(n * n);
  dist.fill(-1);
  const queue = new Int32Array(n);
  for (let s = 0; s < n; s++) {
    const row = s * n;
    let head = 0;
    let tail = 0;
    dist[row + s] = 0;
    queue[tail++] = s;
    while (head < tail) {
      const u = queue[head++];
      const du = dist[row + u] + 1;
      forEachNeighbor(g, u, (v) => {
        if (dist[row + v] === -1) {
          dist[row + v] = du;
          queue[tail++] = v;
        }
      });
    }
  }
  if (ctx) ctx.distMatrix = dist;
  return dist;
}

function isReachableDist(d) {
  return d >= 0 && d < 0x3fffffff && Number.isFinite(d);
}

function getEccentricities(g, ctx) {
  if (ctx && ctx.eccentricities) return ctx.eccentricities;
  const n = g.n;
  const dist = getDistMatrix(g, ctx);
  const ecc = new Int32Array(n);
  for (let u = 0; u < n; u++) {
    let maxD = 0;
    const row = u * n;
    for (let v = 0; v < n; v++) {
      const d = dist[row + v];
      if (isReachableDist(d) && d > maxD) {
        maxD = d;
      }
    }
    ecc[u] = maxD;
  }
  if (ctx) ctx.eccentricities = ecc;
  return ecc;
}

function isConnected(g, ctx) {
  if (ctx && typeof ctx.connected === "boolean") return ctx.connected;
  const n = g.n;
  let connected = true;
  if (n > 1) {
    const dist = getDistMatrix(g, ctx);
    for (let v = 0; v < n; v++) {
      if (!isReachableDist(dist[v])) {
        connected = false;
        break;
      }
    }
  }
  if (ctx) ctx.connected = connected;
  return connected;
}

function getRegularDegree(g, ctx) {
  const n = g.n;
  if (n === 0) return 0;
  const deg = getDegrees(g, ctx);
  const d0 = deg[0];
  for (let u = 1; u < n; u++) {
    if (deg[u] !== d0) return null;
  }
  return d0;
}

function countDistinctEigenvalues(spec, tol) {
  if (spec.length === 0) return 0;
  let count = 1;
  let prev = spec[0];
  for (let i = 1; i < spec.length; i++) {
    const x = spec[i];
    if (Math.abs(x - prev) > tol) {
      count++;
      prev = x;
    }
  }
  return count;
}

// ---------------------------------------------------------------------------
// Boolean algebraic / symmetry predicates
// ---------------------------------------------------------------------------

function checkStronglyRegular(g, ctx) {
  const n = g.n;
  if (n <= 1) return false;
  if (getRegularDegree(g, ctx) === null) return false;
  let adjCn = null;
  let nonAdjCn = null;
  for (let u = 0; u < n; u++) {
    for (let v = u + 1; v < n; v++) {
      const cn = commonNeighbors(g, u, v);
      if (hasEdge(g, u, v)) {
        if (adjCn === null) adjCn = cn;
        else if (adjCn !== cn) return false;
      } else {
        if (nonAdjCn === null) nonAdjCn = cn;
        else if (nonAdjCn !== cn) return false;
      }
    }
  }
  return true;
}

function checkDistanceRegular(g, ctx) {
  const n = g.n;
  if (n <= 1) return true;
  if (!isConnected(g, ctx) || getRegularDegree(g, ctx) === null) return false;
  const dist = getDistMatrix(g, ctx);
  let diam = 0;
  for (let i = 0; i < dist.length; i++) {
    const d = dist[i];
    if (isReachableDist(d) && d > diam) diam = d;
  }
  const params = new Array(diam + 1).fill(null);
  for (let u = 0; u < n; u++) {
    const rowU = u * n;
    for (let v = 0; v < n; v++) {
      const d = dist[rowU + v];
      let cD = 0;
      let aD = 0;
      let bD = 0;
      forEachNeighbor(g, v, (w) => {
        const dw = dist[rowU + w];
        if (dw + 1 === d) cD++;
        else if (dw === d) aD++;
        else if (dw === d + 1) bD++;
      });
      const prev = params[d];
      if (prev === null) {
        params[d] = [cD, aD, bD];
      } else if (prev[0] !== cD || prev[1] !== aD || prev[2] !== bD) {
        return false;
      }
    }
  }
  return true;
}

function checkRamanujanLike(g, ctx) {
  const d = getRegularDegree(g, ctx);
  if (d === null || d < 2 || g.n < 2) return false;
  const bound = 2 * Math.sqrt(d - 1) + 1e-6;
  const spec = getAdjSpectrum(g, ctx);
  for (let i = 0; i < spec.length; i++) {
    const lam = spec[i];
    if (Math.abs(Math.abs(lam) - d) <= 1e-6) continue;
    if (Math.abs(lam) > bound) return false;
  }
  return true;
}

function checkWalkRegularSmall(g) {
  const n = g.n;
  if (n <= 1) return true;
  const maxK = Math.min(n, 6);
  // For n <= 64 and k <= 6, max entry <= n^5 <= 2^30 << 2^53 (exact in float64).
  let cur = new Float64Array(n * n);
  for (let i = 0; i < n; i++) {
    cur[i * n + i] = 1;
  }
  let next = new Float64Array(n * n);
  for (let k = 1; k <= maxK; k++) {
    next.fill(0);
    for (let i = 0; i < n; i++) {
      const row = i * n;
      for (let w = 0; w < n; w++) {
        const c = cur[row + w];
        if (c === 0) continue;
        forEachNeighbor(g, w, (j) => {
          next[row + j] += c;
        });
      }
    }
    const d0 = next[0];
    for (let i = 1; i < n; i++) {
      if (next[i * n + i] !== d0) return false;
    }
    const tmp = cur;
    cur = next;
    next = tmp;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Catalog of all 36 spectral, chemical, and algebraic/symmetry properties
// ---------------------------------------------------------------------------

/** @type {Array<{ id: string, label: string, category: 'spectral_chem', kind: 'num'|'bool', group: string, desc: string }>} */
export const SPECTRAL_CHEM_CATALOG = [
  // Adjacency Spectrum (12)
  {
    id: "spectral_radius",
    label: "Spectral Radius",
    category: "spectral_chem",
    kind: "num",
    group: "Adjacency Spectrum",
    desc: "Largest adjacency eigenvalue λ₁.",
  },
  {
    id: "second_eigenvalue",
    label: "Second Eigenvalue",
    category: "spectral_chem",
    kind: "num",
    group: "Adjacency Spectrum",
    desc: "Second largest adjacency eigenvalue λ₂.",
  },
  {
    id: "smallest_eigenvalue",
    label: "Smallest Eigenvalue",
    category: "spectral_chem",
    kind: "num",
    group: "Adjacency Spectrum",
    desc: "Minimum adjacency eigenvalue λₙ.",
  },
  {
    id: "spectral_gap",
    label: "Spectral Gap",
    category: "spectral_chem",
    kind: "num",
    group: "Adjacency Spectrum",
    desc: "Adjacency spectral gap λ₁ − λ₂.",
  },
  {
    id: "graph_energy",
    label: "Graph Energy",
    category: "spectral_chem",
    kind: "num",
    group: "Adjacency Spectrum",
    desc: "Sum of absolute adjacency eigenvalues Σ |λᵢ|.",
  },
  {
    id: "num_positive_eigenvalues",
    label: "Positive Eigenvalues",
    category: "spectral_chem",
    kind: "num",
    group: "Adjacency Spectrum",
    desc: "Count of adjacency eigenvalues λᵢ > 10⁻⁶.",
  },
  {
    id: "num_negative_eigenvalues",
    label: "Negative Eigenvalues",
    category: "spectral_chem",
    kind: "num",
    group: "Adjacency Spectrum",
    desc: "Count of adjacency eigenvalues λᵢ < −10⁻⁶.",
  },
  {
    id: "num_zero_eigenvalues",
    label: "Zero Eigenvalues (Nullity)",
    category: "spectral_chem",
    kind: "num",
    group: "Adjacency Spectrum",
    desc: "Count of adjacency eigenvalues with |λᵢ| ≤ 10⁻⁶.",
  },
  {
    id: "num_distinct_eigenvalues",
    label: "Distinct Eigenvalues",
    category: "spectral_chem",
    kind: "num",
    group: "Adjacency Spectrum",
    desc: "Number of distinct adjacency eigenvalues (tol 10⁻⁵).",
  },
  {
    id: "estrada_index",
    label: "Estrada Index",
    category: "spectral_chem",
    kind: "num",
    group: "Adjacency Spectrum",
    desc: "Subgraph centrality trace Σ exp(λᵢ).",
  },
  {
    id: "spectral_spread",
    label: "Spectral Spread",
    category: "spectral_chem",
    kind: "num",
    group: "Adjacency Spectrum",
    desc: "Range of adjacency spectrum λ₁ − λₙ.",
  },
  {
    id: "adjacency_sum_sq",
    label: "Adjacency Sum of Squares",
    category: "spectral_chem",
    kind: "num",
    group: "Adjacency Spectrum",
    desc: "Trace of A² computed as Σ λᵢ² (= 2m).",
  },

  // Laplacian Spectrum (5)
  {
    id: "algebraic_connectivity",
    label: "Algebraic Connectivity",
    category: "spectral_chem",
    kind: "num",
    group: "Laplacian Spectrum",
    desc: "Fiedler value μ₂, second smallest Laplacian eigenvalue.",
  },
  {
    id: "laplacian_largest",
    label: "Largest Laplacian Eigenvalue",
    category: "spectral_chem",
    kind: "num",
    group: "Laplacian Spectrum",
    desc: "Maximum eigenvalue μₙ of L = D − A.",
  },
  {
    id: "laplacian_energy",
    label: "Laplacian Energy",
    category: "spectral_chem",
    kind: "num",
    group: "Laplacian Spectrum",
    desc: "Sum of deviations Σ |μᵢ − 2m/n|.",
  },
  {
    id: "laplacian_trace",
    label: "Laplacian Trace",
    category: "spectral_chem",
    kind: "num",
    group: "Laplacian Spectrum",
    desc: "Sum of Laplacian eigenvalues Σ μᵢ (= 2m).",
  },
  {
    id: "kirchhoff_index",
    label: "Kirchhoff Index",
    category: "spectral_chem",
    kind: "num",
    group: "Laplacian Spectrum",
    desc: "Resistance distance sum n · Σ_{μᵢ>0} 1/μᵢ (∞ if disconnected).",
  },

  // Chemical & Topological Indices (13)
  {
    id: "first_zagreb_index",
    label: "First Zagreb Index (M₁)",
    category: "spectral_chem",
    kind: "num",
    group: "Chemical & Topological Indices",
    desc: "Sum of squared vertex degrees Σ dᵥ².",
  },
  {
    id: "second_zagreb_index",
    label: "Second Zagreb Index (M₂)",
    category: "spectral_chem",
    kind: "num",
    group: "Chemical & Topological Indices",
    desc: "Sum of endpoint degree products Σ_{uv∈E} dᵤ dᵥ.",
  },
  {
    id: "randic_index",
    label: "Randić Index",
    category: "spectral_chem",
    kind: "num",
    group: "Chemical & Topological Indices",
    desc: "Connectivity index Σ_{uv∈E} (dᵤ dᵥ)⁻¹/².",
  },
  {
    id: "harmonic_index",
    label: "Harmonic Index",
    category: "spectral_chem",
    kind: "num",
    group: "Chemical & Topological Indices",
    desc: "Sum over edges Σ_{uv∈E} 2 / (dᵤ + dᵥ).",
  },
  {
    id: "sombor_index",
    label: "Sombor Index",
    category: "spectral_chem",
    kind: "num",
    group: "Chemical & Topological Indices",
    desc: "Euclidean degree index Σ_{uv∈E} √(dᵤ² + dᵥ²).",
  },
  {
    id: "forgotten_index",
    label: "Forgotten Index (F)",
    category: "spectral_chem",
    kind: "num",
    group: "Chemical & Topological Indices",
    desc: "Sum of cubed vertex degrees Σ dᵥ³.",
  },
  {
    id: "abc_index",
    label: "ABC Index",
    category: "spectral_chem",
    kind: "num",
    group: "Chemical & Topological Indices",
    desc: "Atom-bond connectivity Σ_{uv∈E} √((dᵤ + dᵥ − 2) / (dᵤ dᵥ)).",
  },
  {
    id: "ga_index",
    label: "Geometric-Arithmetic Index",
    category: "spectral_chem",
    kind: "num",
    group: "Chemical & Topological Indices",
    desc: "Ratio index Σ_{uv∈E} 2√(dᵤ dᵥ) / (dᵤ + dᵥ).",
  },
  {
    id: "hyper_zagreb_index",
    label: "Hyper-Zagreb Index",
    category: "spectral_chem",
    kind: "num",
    group: "Chemical & Topological Indices",
    desc: "Sum of squared degree sums Σ_{uv∈E} (dᵤ + dᵥ)².",
  },
  {
    id: "eccentric_connectivity_index",
    label: "Eccentric Connectivity Index",
    category: "spectral_chem",
    kind: "num",
    group: "Chemical & Topological Indices",
    desc: "Degree-weighted eccentricity sum Σ dᵥ · ecc(v).",
  },
  {
    id: "total_eccentricity",
    label: "Total Eccentricity",
    category: "spectral_chem",
    kind: "num",
    group: "Chemical & Topological Indices",
    desc: "Sum of eccentricities Σ ecc(v) across all vertices.",
  },
  {
    id: "avg_eccentricity",
    label: "Average Eccentricity",
    category: "spectral_chem",
    kind: "num",
    group: "Chemical & Topological Indices",
    desc: "Mean vertex eccentricity (1/n) Σ ecc(v).",
  },
  {
    id: "zagreb_coindex_m1",
    label: "First Zagreb Coindex (M̄₁)",
    category: "spectral_chem",
    kind: "num",
    group: "Chemical & Topological Indices",
    desc: "Non-edge degree sum (n − 1)·2m − M₁(G).",
  },

  // Spectral Flags (6)
  {
    id: "is_integral_spectrum",
    label: "Integral Spectrum",
    category: "spectral_chem",
    kind: "bool",
    group: "Spectral Flags",
    desc: "All adjacency eigenvalues are integers (tol 10⁻⁵).",
  },
  {
    id: "is_symmetric_spectrum",
    label: "Symmetric Spectrum",
    category: "spectral_chem",
    kind: "bool",
    group: "Spectral Flags",
    desc: "Adjacency spectrum is symmetric about 0 (λᵢ = −λₙ₊₁₋ᵢ).",
  },
  {
    id: "is_strongly_regular",
    label: "Strongly Regular",
    category: "spectral_chem",
    kind: "bool",
    group: "Spectral Flags",
    desc: "Regular with constant common neighbors for adjacent and non-adjacent pairs.",
  },
  {
    id: "is_distance_regular",
    label: "Distance Regular",
    category: "spectral_chem",
    kind: "bool",
    group: "Spectral Flags",
    desc: "Connected regular graph with constant intersection numbers (cᵢ, aᵢ, bᵢ).",
  },
  {
    id: "is_ramanujan_like",
    label: "Ramanujan-like",
    category: "spectral_chem",
    kind: "bool",
    group: "Spectral Flags",
    desc: "d-regular (d ≥ 2) with all non-trivial |λ| ≤ 2√(d − 1).",
  },
  {
    id: "is_walk_regular_small",
    label: "Walk-Regular (k ≤ 6)",
    category: "spectral_chem",
    kind: "bool",
    group: "Spectral Flags",
    desc: "All vertices share identical diagonal entries (Aᵏ)ᵢᵢ for k ≤ min(n, 6).",
  },
];

// ---------------------------------------------------------------------------
// Evaluators
// ---------------------------------------------------------------------------

/**
 * Evaluate a numeric spectral or chemical/topological-index property by name.
 * Returns `null` if `name` is not a numeric spectral/chem property.
 */
export function evalSpectralChemNum(g, name, ctx = null) {
  const n = g.n;
  switch (name) {
    // Adjacency spectrum (12)
    case "spectral_radius": {
      const spec = getAdjSpectrum(g, ctx);
      return spec.length > 0 ? spec[0] : 0;
    }
    case "second_eigenvalue": {
      const spec = getAdjSpectrum(g, ctx);
      return spec.length > 1 ? spec[1] : 0;
    }
    case "smallest_eigenvalue": {
      const spec = getAdjSpectrum(g, ctx);
      return spec.length > 0 ? spec[spec.length - 1] : 0;
    }
    case "spectral_gap": {
      if (n < 2) return 0;
      const spec = getAdjSpectrum(g, ctx);
      return spec.length >= 2 ? spec[0] - spec[1] : 0;
    }
    case "graph_energy": {
      const spec = getAdjSpectrum(g, ctx);
      let sum = 0;
      for (let i = 0; i < spec.length; i++) sum += Math.abs(spec[i]);
      return sum;
    }
    case "num_positive_eigenvalues": {
      const spec = getAdjSpectrum(g, ctx);
      let count = 0;
      for (let i = 0; i < spec.length; i++) {
        if (spec[i] > 1e-6) count++;
      }
      return count;
    }
    case "num_negative_eigenvalues": {
      const spec = getAdjSpectrum(g, ctx);
      let count = 0;
      for (let i = 0; i < spec.length; i++) {
        if (spec[i] < -1e-6) count++;
      }
      return count;
    }
    case "num_zero_eigenvalues": {
      const spec = getAdjSpectrum(g, ctx);
      let count = 0;
      for (let i = 0; i < spec.length; i++) {
        if (Math.abs(spec[i]) <= 1e-6) count++;
      }
      return count;
    }
    case "num_distinct_eigenvalues": {
      const spec = getAdjSpectrum(g, ctx);
      return countDistinctEigenvalues(spec, 1e-5);
    }
    case "estrada_index": {
      const spec = getAdjSpectrum(g, ctx);
      let sum = 0;
      for (let i = 0; i < spec.length; i++) sum += Math.exp(spec[i]);
      return sum;
    }
    case "spectral_spread": {
      const spec = getAdjSpectrum(g, ctx);
      return spec.length === 0 ? 0 : spec[0] - spec[spec.length - 1];
    }
    case "adjacency_sum_sq": {
      const spec = getAdjSpectrum(g, ctx);
      let sum = 0;
      for (let i = 0; i < spec.length; i++) sum += spec[i] * spec[i];
      return sum;
    }

    // Laplacian spectrum (5)
    case "algebraic_connectivity": {
      const lap = getLapSpectrum(g, ctx);
      return lap.length < 2 ? 0 : lap[1];
    }
    case "laplacian_largest": {
      const lap = getLapSpectrum(g, ctx);
      return lap.length > 0 ? lap[lap.length - 1] : 0;
    }
    case "laplacian_energy": {
      if (n === 0) return 0;
      const lap = getLapSpectrum(g, ctx);
      const avgDeg = (2 * getEdgeCount(g, ctx)) / n;
      let sum = 0;
      for (let i = 0; i < lap.length; i++) {
        sum += Math.abs(lap[i] - avgDeg);
      }
      return sum;
    }
    case "laplacian_trace": {
      const lap = getLapSpectrum(g, ctx);
      let sum = 0;
      for (let i = 0; i < lap.length; i++) sum += lap[i];
      return sum;
    }
    case "kirchhoff_index": {
      if (n <= 1) return 0;
      if (!isConnected(g, ctx)) return Infinity;
      const lap = getLapSpectrum(g, ctx);
      let sumInv = 0;
      for (let i = 0; i < lap.length; i++) {
        const mu = lap[i];
        if (mu > 1e-6) sumInv += 1 / mu;
      }
      return n * sumInv;
    }

    // Chemical / topological indices (13)
    case "first_zagreb_index": {
      const deg = getDegrees(g, ctx);
      let sum = 0;
      for (let u = 0; u < n; u++) sum += deg[u] * deg[u];
      return sum;
    }
    case "second_zagreb_index": {
      const deg = getDegrees(g, ctx);
      const edges = getEdgeList(g, ctx);
      let sum = 0;
      for (let i = 0; i < edges.length; i++) {
        const [u, v] = edges[i];
        sum += deg[u] * deg[v];
      }
      return sum;
    }
    case "randic_index": {
      const deg = getDegrees(g, ctx);
      const edges = getEdgeList(g, ctx);
      let sum = 0;
      for (let i = 0; i < edges.length; i++) {
        const [u, v] = edges[i];
        const prod = deg[u] * deg[v];
        if (prod > 0) sum += 1 / Math.sqrt(prod);
      }
      return sum;
    }
    case "harmonic_index": {
      const deg = getDegrees(g, ctx);
      const edges = getEdgeList(g, ctx);
      let sum = 0;
      for (let i = 0; i < edges.length; i++) {
        const [u, v] = edges[i];
        const s = deg[u] + deg[v];
        if (s > 0) sum += 2 / s;
      }
      return sum;
    }
    case "sombor_index": {
      const deg = getDegrees(g, ctx);
      const edges = getEdgeList(g, ctx);
      let sum = 0;
      for (let i = 0; i < edges.length; i++) {
        const [u, v] = edges[i];
        sum += Math.sqrt(deg[u] * deg[u] + deg[v] * deg[v]);
      }
      return sum;
    }
    case "forgotten_index": {
      const deg = getDegrees(g, ctx);
      let sum = 0;
      for (let u = 0; u < n; u++) {
        const d = deg[u];
        sum += d * d * d;
      }
      return sum;
    }
    case "abc_index": {
      const deg = getDegrees(g, ctx);
      const edges = getEdgeList(g, ctx);
      let sum = 0;
      for (let i = 0; i < edges.length; i++) {
        const [u, v] = edges[i];
        const du = deg[u];
        const dv = deg[v];
        const num = du + dv - 2;
        if (du > 0 && dv > 0 && num > 0) {
          sum += Math.sqrt(num / (du * dv));
        }
      }
      return sum;
    }
    case "ga_index": {
      const deg = getDegrees(g, ctx);
      const edges = getEdgeList(g, ctx);
      let sum = 0;
      for (let i = 0; i < edges.length; i++) {
        const [u, v] = edges[i];
        const du = deg[u];
        const dv = deg[v];
        const s = du + dv;
        if (s > 0) sum += (2 * Math.sqrt(du * dv)) / s;
      }
      return sum;
    }
    case "hyper_zagreb_index": {
      const deg = getDegrees(g, ctx);
      const edges = getEdgeList(g, ctx);
      let sum = 0;
      for (let i = 0; i < edges.length; i++) {
        const [u, v] = edges[i];
        const s = deg[u] + deg[v];
        sum += s * s;
      }
      return sum;
    }
    case "eccentric_connectivity_index": {
      const ecc = getEccentricities(g, ctx);
      const deg = getDegrees(g, ctx);
      let sum = 0;
      for (let u = 0; u < n; u++) {
        sum += deg[u] * ecc[u];
      }
      return sum;
    }
    case "total_eccentricity": {
      const ecc = getEccentricities(g, ctx);
      let sum = 0;
      for (let u = 0; u < n; u++) sum += ecc[u];
      return sum;
    }
    case "avg_eccentricity": {
      if (n === 0) return 0;
      const ecc = getEccentricities(g, ctx);
      let sum = 0;
      for (let u = 0; u < n; u++) sum += ecc[u];
      return sum / n;
    }
    case "zagreb_coindex_m1": {
      if (n <= 1) return 0;
      const deg = getDegrees(g, ctx);
      const m = getEdgeCount(g, ctx);
      let m1 = 0;
      for (let u = 0; u < n; u++) m1 += deg[u] * deg[u];
      return (n - 1) * 2 * m - m1;
    }

    default:
      return null;
  }
}

/**
 * Evaluate a boolean algebraic or symmetry property by name.
 * Returns `null` if `name` is not a boolean spectral/chem property.
 */
export function evalSpectralChemBool(g, name, ctx = null) {
  switch (name) {
    case "is_integral_spectrum": {
      const spec = getAdjSpectrum(g, ctx);
      for (let i = 0; i < spec.length; i++) {
        if (Math.abs(spec[i] - Math.round(spec[i])) > 1e-5) return false;
      }
      return true;
    }
    case "is_symmetric_spectrum": {
      const spec = getAdjSpectrum(g, ctx);
      const len = spec.length;
      for (let i = 0; i < len; i++) {
        if (Math.abs(spec[i] + spec[len - 1 - i]) > 1e-5) return false;
      }
      return true;
    }
    case "is_strongly_regular":
      return checkStronglyRegular(g, ctx);
    case "is_distance_regular":
      return checkDistanceRegular(g, ctx);
    case "is_ramanujan_like":
      return checkRamanujanLike(g, ctx);
    case "is_walk_regular_small":
      return checkWalkRegularSmall(g);
    default:
      return null;
  }
}

/**
 * Evaluate all 36 spectral, chemical, and algebraic/symmetry properties into a plain object.
 * Shares cached spectra, degrees, edges, and distances via `ctx` (or a fresh local cache).
 */
export function evalSpectralChemAll(g, ctx = null) {
  const c = ctx || {};
  const out = {};
  for (let i = 0; i < SPECTRAL_CHEM_CATALOG.length; i++) {
    const { id, kind } = SPECTRAL_CHEM_CATALOG[i];
    out[id] =
      kind === "bool"
        ? evalSpectralChemBool(g, id, c)
        : evalSpectralChemNum(g, id, c);
  }
  return out;
}
