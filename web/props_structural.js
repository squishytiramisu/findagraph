/**
 * findagraph — Structural, degree, distance, cycle, and graph-class property evaluators.
 *
 * Pure zero-dependency ES module porting all 51 `STRUCTURAL_PROPERTIES` (26 numeric, 25 boolean)
 * from `src/props_structural.rs` with exact mathematical semantics.
 *
 * Compatible with `web/engine.js` graphs: `{ n, adj: Uint32Array(2 * n) }` (up to MAX_N = 64).
 */

// ---------------------------------------------------------------------------
// Fast 32-bit & BigInt bitmask utilities
// ---------------------------------------------------------------------------

function popcount32(x) {
  x = x - ((x >>> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function ctz32(x) {
  return 31 - Math.clz32(x & -x);
}

function rowPopcount(adj, u) {
  return popcount32(adj[2 * u]) + popcount32(adj[2 * u + 1]);
}

function hasEdgeBit(adj, u, v) {
  return ((adj[2 * u + (v >>> 5)] >>> (v & 31)) & 1) === 1;
}

function allLo(n) {
  return n >= 32 ? 0xffffffff : ((1 << n) - 1) >>> 0;
}

function allHi(n) {
  return n <= 32 ? 0 : n >= 64 ? 0xffffffff : ((1 << (n - 32)) - 1) >>> 0;
}

function upperMask(shift) {
  if (shift >= 32) {
    return {
      lo: 0,
      hi: shift >= 64 ? 0 : (0xffffffff << (shift - 32)) >>> 0,
    };
  }
  return {
    lo: (0xffffffff << shift) >>> 0,
    hi: 0xffffffff,
  };
}

function allBigMask(n) {
  return n <= 0 ? 0n : (1n << BigInt(n)) - 1n;
}

function popcountBig(x) {
  let c = 0;
  while (x !== 0n) {
    x &= x - 1n;
    c++;
  }
  return c;
}

function ctzBig(x) {
  let lo = Number(x & 0xffffffffn) >>> 0;
  if (lo !== 0) return ctz32(lo);
  return 32 + ctz32(Number((x >> 32n) & 0xffffffffn) >>> 0);
}

function rowsToBig(g) {
  const { n, adj } = g;
  const rows = new Array(n);
  for (let u = 0; u < n; u++) {
    rows[u] = BigInt(adj[2 * u]) | (BigInt(adj[2 * u + 1]) << 32n);
  }
  return rows;
}

// ---------------------------------------------------------------------------
// Catalog (51 unique properties: 26 numeric, 25 boolean)
// ---------------------------------------------------------------------------

export const STRUCTURAL_CATALOG = [
  // Size & Density (5)
  { id: 'order', label: 'Order', category: 'structural', kind: 'num', group: 'Size & Density', desc: 'Number of vertices |V|.' },
  { id: 'size', label: 'Size', category: 'structural', kind: 'num', group: 'Size & Density', desc: 'Number of undirected edges |E|.' },
  { id: 'density', label: 'Density', category: 'structural', kind: 'num', group: 'Size & Density', desc: 'Edge density 2|E| / (|V|(|V|-1)).' },
  { id: 'is_empty', label: 'Empty', category: 'structural', kind: 'bool', group: 'Size & Density', desc: 'Contains no edges (|E| = 0).' },
  { id: 'is_complete', label: 'Complete', category: 'structural', kind: 'bool', group: 'Size & Density', desc: 'Every distinct pair of vertices is adjacent (Kₙ).' },

  // Degrees (12)
  { id: 'min_degree', label: 'Min Degree', category: 'structural', kind: 'num', group: 'Degrees', desc: 'Minimum vertex degree δ(G).' },
  { id: 'max_degree', label: 'Max Degree', category: 'structural', kind: 'num', group: 'Degrees', desc: 'Maximum vertex degree Δ(G).' },
  { id: 'degree_span', label: 'Degree Span', category: 'structural', kind: 'num', group: 'Degrees', desc: 'Difference Δ(G) − δ(G).' },
  { id: 'degree_sum', label: 'Degree Sum', category: 'structural', kind: 'num', group: 'Degrees', desc: 'Sum of all vertex degrees (2|E|).' },
  { id: 'degree_variance', label: 'Degree Variance', category: 'structural', kind: 'num', group: 'Degrees', desc: 'Population variance of the degree sequence.' },
  { id: 'num_leaves', label: 'Leaves', category: 'structural', kind: 'num', group: 'Degrees', desc: 'Number of vertices of degree 1.' },
  { id: 'num_isolated', label: 'Isolated Vertices', category: 'structural', kind: 'num', group: 'Degrees', desc: 'Number of vertices of degree 0.' },
  { id: 'num_universal', label: 'Universal Vertices', category: 'structural', kind: 'num', group: 'Degrees', desc: 'Number of vertices adjacent to all other vertices.' },
  { id: 'degeneracy', label: 'Degeneracy', category: 'structural', kind: 'num', group: 'Degrees', desc: 'Maximum minimum degree over all non-empty subgraphs (k-core).' },
  { id: 'is_regular', label: 'Regular', category: 'structural', kind: 'bool', group: 'Degrees', desc: 'All vertices have the same degree.' },
  { id: 'is_cubic', label: 'Cubic', category: 'structural', kind: 'bool', group: 'Degrees', desc: 'Non-empty 3-regular graph.' },
  { id: 'is_quartic', label: 'Quartic', category: 'structural', kind: 'bool', group: 'Degrees', desc: 'Non-empty 4-regular graph.' },

  // Connectivity (9)
  { id: 'num_bridges', label: 'Bridges', category: 'structural', kind: 'num', group: 'Connectivity', desc: 'Number of cut-edges whose removal increases components.' },
  { id: 'num_articulation_points', label: 'Articulation Points', category: 'structural', kind: 'num', group: 'Connectivity', desc: 'Number of cut-vertices whose removal increases components.' },
  { id: 'num_components', label: 'Components', category: 'structural', kind: 'num', group: 'Connectivity', desc: 'Number of connected components.' },
  { id: 'largest_component', label: 'Largest Component', category: 'structural', kind: 'num', group: 'Connectivity', desc: 'Vertex count of the largest connected component.' },
  { id: 'is_connected', label: 'Connected', category: 'structural', kind: 'bool', group: 'Connectivity', desc: 'Every pair of vertices is joined by a path.' },
  { id: 'is_biconnected', label: 'Biconnected', category: 'structural', kind: 'bool', group: 'Connectivity', desc: '2-vertex-connected (|V| > 2, no cut-vertices).' },
  { id: 'is_bridgeless', label: 'Bridgeless', category: 'structural', kind: 'bool', group: 'Connectivity', desc: 'Connected and free of cut-edges (2-edge-connected).' },
  { id: 'is_tree', label: 'Tree', category: 'structural', kind: 'bool', group: 'Connectivity', desc: 'Connected acyclic graph (|E| = |V| − 1).' },
  { id: 'is_forest', label: 'Forest', category: 'structural', kind: 'bool', group: 'Connectivity', desc: 'Acyclic graph (|E| + components = |V|).' },

  // Distances (4)
  { id: 'radius', label: 'Radius', category: 'structural', kind: 'num', group: 'Distances', desc: 'Minimum vertex eccentricity (connected graphs).' },
  { id: 'diameter', label: 'Diameter', category: 'structural', kind: 'num', group: 'Distances', desc: 'Maximum shortest-path distance (connected graphs).' },
  { id: 'wiener_index', label: 'Wiener Index', category: 'structural', kind: 'num', group: 'Distances', desc: 'Sum of shortest-path distances over all unordered pairs.' },
  { id: 'avg_distance', label: 'Avg Distance', category: 'structural', kind: 'num', group: 'Distances', desc: 'Mean shortest-path distance over all unordered pairs.' },

  // Cycles & Girth (5)
  { id: 'girth', label: 'Girth', category: 'structural', kind: 'num', group: 'Cycles & Girth', desc: 'Length of the shortest cycle (∞ if acyclic).' },
  { id: 'is_eulerian', label: 'Eulerian', category: 'structural', kind: 'bool', group: 'Cycles & Girth', desc: 'Has a closed trail visiting every edge once.' },
  { id: 'is_semi_eulerian', label: 'Semi-Eulerian', category: 'structural', kind: 'bool', group: 'Cycles & Girth', desc: 'Has an open Eulerian trail (exactly 2 odd-degree vertices).' },
  { id: 'is_hamiltonian', label: 'Hamiltonian', category: 'structural', kind: 'bool', group: 'Cycles & Girth', desc: 'Contains a spanning cycle visiting every vertex once.' },
  { id: 'is_traceable', label: 'Traceable', category: 'structural', kind: 'bool', group: 'Cycles & Girth', desc: 'Contains a Hamiltonian path visiting every vertex once.' },

  // Symmetry & Subgraphs (9)
  { id: 'num_triangles', label: 'Triangles', category: 'structural', kind: 'num', group: 'Symmetry & Subgraphs', desc: 'Number of K₃ subgraphs.' },
  { id: 'num_c4', label: '4-Cycles', category: 'structural', kind: 'num', group: 'Symmetry & Subgraphs', desc: 'Number of C₄ subgraphs (not necessarily induced).' },
  { id: 'num_claws', label: 'Induced Claws', category: 'structural', kind: 'num', group: 'Symmetry & Subgraphs', desc: 'Number of induced K₁,₃ subgraphs.' },
  { id: 'num_k4', label: 'K₄ Subgraphs', category: 'structural', kind: 'num', group: 'Symmetry & Subgraphs', desc: 'Number of 4-cliques.' },
  { id: 'num_p3_induced', label: 'Induced P₃', category: 'structural', kind: 'num', group: 'Symmetry & Subgraphs', desc: 'Number of induced 3-vertex paths (open wedges).' },
  { id: 'is_triangle_free', label: 'Triangle-Free', category: 'structural', kind: 'bool', group: 'Symmetry & Subgraphs', desc: 'Contains no K₃ subgraph.' },
  { id: 'is_c4_free', label: 'C₄-Free', category: 'structural', kind: 'bool', group: 'Symmetry & Subgraphs', desc: 'Contains no C₄ subgraph.' },
  { id: 'is_claw_free', label: 'Claw-Free', category: 'structural', kind: 'bool', group: 'Symmetry & Subgraphs', desc: 'Contains no induced K₁,₃ subgraph.' },
  { id: 'is_self_complementary', label: 'Self-Complementary', category: 'structural', kind: 'bool', group: 'Symmetry & Subgraphs', desc: 'Isomorphic to its complement graph.' },

  // Special (7)
  { id: 'is_bipartite', label: 'Bipartite', category: 'structural', kind: 'bool', group: 'Special', desc: '2-colorable (contains no odd cycles).' },
  { id: 'is_complete_bipartite', label: 'Complete Bipartite', category: 'structural', kind: 'bool', group: 'Special', desc: 'Complete bipartite graph Kₐ,ᵦ with a, b > 0.' },
  { id: 'is_chordal', label: 'Chordal', category: 'structural', kind: 'bool', group: 'Special', desc: 'Every cycle of length ≥ 4 has a chord.' },
  { id: 'is_split', label: 'Split', category: 'structural', kind: 'bool', group: 'Special', desc: 'Vertices partition into a clique and an independent set.' },
  { id: 'is_threshold', label: 'Threshold', category: 'structural', kind: 'bool', group: 'Special', desc: 'Constructible by repeatedly adding isolated or universal vertices.' },
  { id: 'is_cograph', label: 'Cograph', category: 'structural', kind: 'bool', group: 'Special', desc: 'Contains no induced 4-vertex path (P₄-free).' },
  { id: 'is_planar', label: 'Planar', category: 'structural', kind: 'bool', group: 'Special', desc: 'Can be drawn in the plane without edge crossings.' },
];

// ---------------------------------------------------------------------------
// Lazy cache helpers over optional `ctx`
// ---------------------------------------------------------------------------

function getDegrees(g, ctx) {
  if (ctx && Array.isArray(ctx.degrees)) return ctx.degrees;
  const { n, adj } = g;
  const degs = new Array(n);
  for (let u = 0; u < n; u++) {
    degs[u] = rowPopcount(adj, u);
  }
  if (ctx) ctx.degrees = degs;
  return degs;
}

function getEdgeCount(g, ctx) {
  if (ctx && typeof ctx.m === 'number') return ctx.m;
  const degs = getDegrees(g, ctx);
  let sum = 0;
  for (let i = 0; i < degs.length; i++) sum += degs[i];
  const m = sum >>> 1;
  if (ctx) ctx.m = m;
  return m;
}

function getComponentSizes(g, ctx) {
  if (ctx && ctx._compSizes) return ctx._compSizes;
  const { n, adj } = g;
  let unvLo = allLo(n);
  let unvHi = allHi(n);
  const sizes = [];
  while (unvLo !== 0 || unvHi !== 0) {
    const start = unvLo !== 0 ? ctz32(unvLo) : 32 + ctz32(unvHi);
    let visLo = start < 32 ? (1 << start) >>> 0 : 0;
    let visHi = start >= 32 ? (1 << (start - 32)) >>> 0 : 0;
    let frLo = visLo;
    let frHi = visHi;
    while (frLo !== 0 || frHi !== 0) {
      let nxLo = 0;
      let nxHi = 0;
      let f = frLo;
      while (f !== 0) {
        const u = ctz32(f);
        nxLo |= adj[2 * u];
        nxHi |= adj[2 * u + 1];
        f &= f - 1;
      }
      f = frHi;
      while (f !== 0) {
        const u = 32 + ctz32(f);
        nxLo |= adj[2 * u];
        nxHi |= adj[2 * u + 1];
        f &= f - 1;
      }
      nxLo = (nxLo & ~visLo) >>> 0;
      nxHi = (nxHi & ~visHi) >>> 0;
      visLo = (visLo | nxLo) >>> 0;
      visHi = (visHi | nxHi) >>> 0;
      frLo = nxLo;
      frHi = nxHi;
    }
    sizes.push(popcount32(visLo) + popcount32(visHi));
    unvLo = (unvLo & ~visLo) >>> 0;
    unvHi = (unvHi & ~visHi) >>> 0;
  }
  if (ctx) ctx._compSizes = sizes;
  return sizes;
}

function isConnected(g, ctx) {
  if (g.n <= 1) return true;
  return getComponentSizes(g, ctx).length === 1;
}

function nonIsolatedSingleComponent(g, ctx) {
  const { n, adj } = g;
  const degs = getDegrees(g, ctx);
  let actLo = 0;
  let actHi = 0;
  for (let u = 0; u < n; u++) {
    if (degs[u] > 0) {
      if (u < 32) actLo |= 1 << u;
      else actHi |= 1 << (u - 32);
    }
  }
  actLo >>>= 0;
  actHi >>>= 0;
  if (actLo === 0 && actHi === 0) return true;
  const start = actLo !== 0 ? ctz32(actLo) : 32 + ctz32(actHi);
  let visLo = start < 32 ? (1 << start) >>> 0 : 0;
  let visHi = start >= 32 ? (1 << (start - 32)) >>> 0 : 0;
  let frLo = visLo;
  let frHi = visHi;
  while (frLo !== 0 || frHi !== 0) {
    let nxLo = 0;
    let nxHi = 0;
    let f = frLo;
    while (f !== 0) {
      const u = ctz32(f);
      nxLo |= adj[2 * u];
      nxHi |= adj[2 * u + 1];
      f &= f - 1;
    }
    f = frHi;
    while (f !== 0) {
      const u = 32 + ctz32(f);
      nxLo |= adj[2 * u];
      nxHi |= adj[2 * u + 1];
      f &= f - 1;
    }
    nxLo = (nxLo & actLo & ~visLo) >>> 0;
    nxHi = (nxHi & actHi & ~visHi) >>> 0;
    visLo = (visLo | nxLo) >>> 0;
    visHi = (visHi | nxHi) >>> 0;
    frLo = nxLo;
    frHi = nxHi;
  }
  return visLo === actLo && visHi === actHi;
}

/**
 * Tarjan's O(n + m) DFS returning `{ bridges, articulationPoints }`.
 */
function getBridgesAndAP(g, ctx) {
  if (ctx && ctx._bridgesAP) return ctx._bridgesAP;
  const { n, adj } = g;
  if (n <= 1) {
    const res = { bridges: 0, ap: 0 };
    if (ctx) ctx._bridgesAP = res;
    return res;
  }
  const disc = new Int32Array(n);
  const low = new Int32Array(n);
  const isAP = new Uint8Array(n);
  let timer = 0;
  let bridges = 0;

  function dfs(u, parent) {
    timer++;
    disc[u] = timer;
    low[u] = timer;
    let children = 0;

    let lo = adj[2 * u];
    while (lo !== 0) {
      const v = ctz32(lo);
      lo &= lo - 1;
      if (disc[v] === 0) {
        children++;
        dfs(v, u);
        if (low[v] < low[u]) low[u] = low[v];
        if (low[v] > disc[u]) bridges++;
        if (parent !== -1 && low[v] >= disc[u]) isAP[u] = 1;
      } else if (v !== parent && disc[v] < low[u]) {
        low[u] = disc[v];
      }
    }
    let hi = adj[2 * u + 1];
    while (hi !== 0) {
      const v = 32 + ctz32(hi);
      hi &= hi - 1;
      if (disc[v] === 0) {
        children++;
        dfs(v, u);
        if (low[v] < low[u]) low[u] = low[v];
        if (low[v] > disc[u]) bridges++;
        if (parent !== -1 && low[v] >= disc[u]) isAP[u] = 1;
      } else if (v !== parent && disc[v] < low[u]) {
        low[u] = disc[v];
      }
    }
    if (parent === -1 && children >= 2) isAP[u] = 1;
  }

  for (let s = 0; s < n; s++) {
    if (disc[s] === 0) dfs(s, -1);
  }
  let ap = 0;
  for (let u = 0; u < n; u++) ap += isAP[u];
  const res = { bridges, ap };
  if (ctx) ctx._bridgesAP = res;
  return res;
}

/**
 * Connected graph distance stats: `{ radius, diameter, wiener, avg }` or `null` if disconnected.
 * Reuses `ctx.distMatrix` (flat Int32Array of size n*n, -1 for unreachable) if present.
 */
function getDistanceStats(g, ctx) {
  if (ctx && ctx._distStats !== undefined) return ctx._distStats;
  const { n, adj } = g;
  if (n <= 1) {
    const res = { radius: 0, diameter: 0, wiener: 0, avg: 0 };
    if (ctx) ctx._distStats = res;
    return res;
  }

  if (ctx && ctx.distMatrix) {
    const dm = ctx.distMatrix;
    let radius = Infinity;
    let diameter = 0;
    let distSum = 0;
    for (let s = 0; s < n; s++) {
      let ecc = 0;
      const base = s * n;
      for (let t = 0; t < n; t++) {
        const d = dm[base + t];
        if (d < 0 || !Number.isFinite(d)) {
          ctx._distStats = null;
          return null;
        }
        distSum += d;
        if (d > ecc) ecc = d;
      }
      if (ecc < radius) radius = ecc;
      if (ecc > diameter) diameter = ecc;
    }
    const wiener = distSum / 2;
    const pairs = (n * (n - 1)) / 2;
    const res = { radius, diameter, wiener, avg: wiener / pairs };
    ctx._distStats = res;
    return res;
  }

  const dist = new Int32Array(n);
  const queue = new Int32Array(n);
  let radius = Infinity;
  let diameter = 0;
  let distSum = 0;

  for (let s = 0; s < n; s++) {
    dist.fill(-1);
    dist[s] = 0;
    queue[0] = s;
    let head = 0;
    let tail = 1;
    let ecc = 0;
    while (head < tail) {
      const u = queue[head++];
      const nd = dist[u] + 1;
      let lo = adj[2 * u];
      while (lo !== 0) {
        const v = ctz32(lo);
        lo &= lo - 1;
        if (dist[v] === -1) {
          dist[v] = nd;
          distSum += nd;
          if (nd > ecc) ecc = nd;
          queue[tail++] = v;
        }
      }
      let hi = adj[2 * u + 1];
      while (hi !== 0) {
        const v = 32 + ctz32(hi);
        hi &= hi - 1;
        if (dist[v] === -1) {
          dist[v] = nd;
          distSum += nd;
          if (nd > ecc) ecc = nd;
          queue[tail++] = v;
        }
      }
    }
    if (tail < n) {
      if (ctx) ctx._distStats = null;
      return null;
    }
    if (ecc < radius) radius = ecc;
    if (ecc > diameter) diameter = ecc;
  }

  const wiener = distSum / 2;
  const pairs = (n * (n - 1)) / 2;
  const res = { radius, diameter, wiener, avg: wiener / pairs };
  if (ctx) ctx._distStats = res;
  return res;
}

function getGirth(g, ctx) {
  if (ctx && ctx._girth !== undefined) return ctx._girth;
  const { n, adj } = g;
  let best = Infinity;
  const dist = new Int32Array(n);
  const parent = new Int32Array(n);
  const queue = new Int32Array(n);

  for (let s = 0; s < n; s++) {
    dist.fill(-1);
    parent.fill(-1);
    dist[s] = 0;
    queue[0] = s;
    let head = 0;
    let tail = 1;
    while (head < tail) {
      const u = queue[head++];
      const du = dist[u];
      if (du * 2 >= best) break;
      let lo = adj[2 * u];
      while (lo !== 0) {
        const v = ctz32(lo);
        lo &= lo - 1;
        if (dist[v] === -1) {
          dist[v] = du + 1;
          parent[v] = u;
          queue[tail++] = v;
        } else if (parent[u] !== v) {
          const cand = du + dist[v] + 1;
          if (cand < best) best = cand;
        }
      }
      let hi = adj[2 * u + 1];
      while (hi !== 0) {
        const v = 32 + ctz32(hi);
        hi &= hi - 1;
        if (dist[v] === -1) {
          dist[v] = du + 1;
          parent[v] = u;
          queue[tail++] = v;
        } else if (parent[u] !== v) {
          const cand = du + dist[v] + 1;
          if (cand < best) best = cand;
        }
      }
    }
  }
  if (ctx) ctx._girth = best;
  return best;
}

function getNumTriangles(g, ctx) {
  if (ctx && ctx._triangles !== undefined) return ctx._triangles;
  const { n, adj } = g;
  let sum = 0;
  for (let u = 0; u < n; u++) {
    const uLo = adj[2 * u];
    const uHi = adj[2 * u + 1];
    const up = upperMask(u + 1);
    let lo = (uLo & up.lo) >>> 0;
    while (lo !== 0) {
      const v = ctz32(lo);
      lo &= lo - 1;
      sum += popcount32(uLo & adj[2 * v]) + popcount32(uHi & adj[2 * v + 1]);
    }
    let hi = (uHi & up.hi) >>> 0;
    while (hi !== 0) {
      const v = 32 + ctz32(hi);
      hi &= hi - 1;
      sum += popcount32(uLo & adj[2 * v]) + popcount32(uHi & adj[2 * v + 1]);
    }
  }
  const res = sum / 3;
  if (ctx) ctx._triangles = res;
  return res;
}

function getNumC4(g, ctx) {
  if (ctx && ctx._c4 !== undefined) return ctx._c4;
  const { n, adj } = g;
  let sum = 0;
  for (let u = 0; u < n; u++) {
    const uLo = adj[2 * u];
    const uHi = adj[2 * u + 1];
    for (let v = u + 1; v < n; v++) {
      const c = popcount32(uLo & adj[2 * v]) + popcount32(uHi & adj[2 * v + 1]);
      if (c >= 2) sum += (c * (c - 1)) / 2;
    }
  }
  const res = sum / 2;
  if (ctx) ctx._c4 = res;
  return res;
}

function getNumClaws(g, ctx) {
  if (ctx && ctx._claws !== undefined) return ctx._claws;
  const { n, adj } = g;
  const degs = getDegrees(g, ctx);
  let total = 0;
  for (let u = 0; u < n; u++) {
    if (degs[u] < 3) continue;
    const nuLo = adj[2 * u];
    const nuHi = adj[2 * u + 1];
    let maLo = nuLo;
    let maHi = nuHi;
    while (maLo !== 0 || maHi !== 0) {
      let a;
      if (maLo !== 0) {
        a = ctz32(maLo);
        maLo &= maLo - 1;
      } else {
        a = 32 + ctz32(maHi);
        maHi &= maHi - 1;
      }
      let mbLo = (maLo & ~adj[2 * a]) >>> 0;
      let mbHi = (maHi & ~adj[2 * a + 1]) >>> 0;
      while (mbLo !== 0 || mbHi !== 0) {
        let b;
        if (mbLo !== 0) {
          b = ctz32(mbLo);
          mbLo &= mbLo - 1;
        } else {
          b = 32 + ctz32(mbHi);
          mbHi &= mbHi - 1;
        }
        total += popcount32(mbLo & ~adj[2 * b]) + popcount32(mbHi & ~adj[2 * b + 1]);
      }
    }
  }
  if (ctx) ctx._claws = total;
  return total;
}

function getNumK4(g, ctx) {
  if (ctx && ctx._k4 !== undefined) return ctx._k4;
  const { n, adj } = g;
  let total = 0;
  for (let u = 0; u < n; u++) {
    const uLo = adj[2 * u];
    const uHi = adj[2 * u + 1];
    const upU = upperMask(u + 1);
    let mvLo = (uLo & upU.lo) >>> 0;
    let mvHi = (uHi & upU.hi) >>> 0;
    while (mvLo !== 0 || mvHi !== 0) {
      let v;
      if (mvLo !== 0) {
        v = ctz32(mvLo);
        mvLo &= mvLo - 1;
      } else {
        v = 32 + ctz32(mvHi);
        mvHi &= mvHi - 1;
      }
      const upV = upperMask(v + 1);
      let cLo = (uLo & adj[2 * v] & upV.lo) >>> 0;
      let cHi = (uHi & adj[2 * v + 1] & upV.hi) >>> 0;
      while (cLo !== 0 || cHi !== 0) {
        let w;
        if (cLo !== 0) {
          w = ctz32(cLo);
          cLo &= cLo - 1;
        } else {
          w = 32 + ctz32(cHi);
          cHi &= cHi - 1;
        }
        total += popcount32(adj[2 * w] & cLo) + popcount32(adj[2 * w + 1] & cHi);
      }
    }
  }
  if (ctx) ctx._k4 = total;
  return total;
}

function getNumP3Induced(g, ctx) {
  if (ctx && ctx._p3 !== undefined) return ctx._p3;
  const { n, adj } = g;
  let total = 0;
  for (let u = 0; u < n; u++) {
    let mLo = adj[2 * u];
    let mHi = adj[2 * u + 1];
    while (mLo !== 0 || mHi !== 0) {
      let a;
      if (mLo !== 0) {
        a = ctz32(mLo);
        mLo &= mLo - 1;
      } else {
        a = 32 + ctz32(mHi);
        mHi &= mHi - 1;
      }
      total += popcount32(mLo & ~adj[2 * a]) + popcount32(mHi & ~adj[2 * a + 1]);
    }
  }
  if (ctx) ctx._p3 = total;
  return total;
}

function getDegeneracy(g, ctx) {
  if (ctx && ctx._degeneracy !== undefined) return ctx._degeneracy;
  const { n, adj } = g;
  if (n === 0) {
    if (ctx) ctx._degeneracy = 0;
    return 0;
  }
  const deg = getDegrees(g, ctx).slice();
  let maxDeg = 0;
  for (let i = 0; i < n; i++) if (deg[i] > maxDeg) maxDeg = deg[i];
  const buckets = Array.from({ length: maxDeg + 1 }, () => []);
  for (let u = 0; u < n; u++) buckets[deg[u]].push(u);

  const removed = new Uint8Array(n);
  let curMin = 0;
  let degen = 0;
  let remaining = n;
  while (remaining > 0) {
    while (curMin < buckets.length && buckets[curMin].length === 0) curMin++;
    if (curMin >= buckets.length) break;
    const u = buckets[curMin].pop();
    if (removed[u] || deg[u] !== curMin) continue;
    removed[u] = 1;
    remaining--;
    if (curMin > degen) degen = curMin;
    let lo = adj[2 * u];
    while (lo !== 0) {
      const v = ctz32(lo);
      lo &= lo - 1;
      if (!removed[v]) {
        const nd = --deg[v];
        buckets[nd].push(v);
        if (nd < curMin) curMin = nd;
      }
    }
    let hi = adj[2 * u + 1];
    while (hi !== 0) {
      const v = 32 + ctz32(hi);
      hi &= hi - 1;
      if (!removed[v]) {
        const nd = --deg[v];
        buckets[nd].push(v);
        if (nd < curMin) curMin = nd;
      }
    }
  }
  if (ctx) ctx._degeneracy = degen;
  return degen;
}

function getBipartiteColoring(g, ctx) {
  if (ctx && ctx._bipColor !== undefined) return ctx._bipColor;
  const { n, adj } = g;
  const color = new Uint8Array(n);
  const stack = [];
  for (let start = 0; start < n; start++) {
    if (color[start] !== 0) continue;
    color[start] = 1;
    stack.push(start);
    while (stack.length > 0) {
      const u = stack.pop();
      const nc = 3 - color[u];
      let lo = adj[2 * u];
      while (lo !== 0) {
        const v = ctz32(lo);
        lo &= lo - 1;
        if (color[v] === 0) {
          color[v] = nc;
          stack.push(v);
        } else if (color[v] !== nc) {
          if (ctx) ctx._bipColor = null;
          return null;
        }
      }
      let hi = adj[2 * u + 1];
      while (hi !== 0) {
        const v = 32 + ctz32(hi);
        hi &= hi - 1;
        if (color[v] === 0) {
          color[v] = nc;
          stack.push(v);
        } else if (color[v] !== nc) {
          if (ctx) ctx._bipColor = null;
          return null;
        }
      }
    }
  }
  if (ctx) ctx._bipColor = color;
  return color;
}

function isBiconnected(g, ctx) {
  const n = g.n;
  if (n <= 2) return false;
  const degs = getDegrees(g, ctx);
  for (let u = 0; u < n; u++) {
    if (degs[u] < 2) return false;
  }
  return isConnected(g, ctx) && getBridgesAndAP(g, ctx).ap === 0;
}

function isBridgeless(g, ctx) {
  const n = g.n;
  if (n <= 1) return true;
  if (getEdgeCount(g, ctx) < n) return false;
  return isConnected(g, ctx) && getBridgesAndAP(g, ctx).bridges === 0;
}

function isCompleteBipartite(g, ctx) {
  const n = g.n;
  if (n < 2) return false;
  const color = getBipartiteColoring(g, ctx);
  if (color === null) return false;
  let a = 0;
  for (let u = 0; u < n; u++) if (color[u] === 1) a++;
  const b = n - a;
  return a > 0 && b > 0 && getEdgeCount(g, ctx) === a * b;
}

/**
 * Exact chordality test using Maximum Cardinality Search (MCS) + PEO verification.
 */
function isChordal(g) {
  const { n, adj } = g;
  if (n <= 3) return true;
  const rows = rowsToBig(g);
  const weight = new Int32Array(n);
  const numbered = new Uint8Array(n);
  const pos = new Int32Array(n);

  for (let step = n - 1; step >= 0; step--) {
    let bestU = -1;
    let bestW = -1;
    for (let u = 0; u < n; u++) {
      if (!numbered[u] && (bestU === -1 || weight[u] > bestW)) {
        bestU = u;
        bestW = weight[u];
      }
    }
    numbered[bestU] = 1;
    pos[bestU] = step;
    let m = rows[bestU];
    while (m !== 0n) {
      const v = ctzBig(m);
      m &= m - 1n;
      if (!numbered[v]) weight[v]++;
    }
  }

  for (let u = 0; u < n; u++) {
    const pu = pos[u];
    let later = 0n;
    let m = rows[u];
    while (m !== 0n) {
      const v = ctzBig(m);
      m &= m - 1n;
      if (pos[v] > pu) later |= 1n << BigInt(v);
    }
    let check = later;
    while (check !== 0n) {
      const v = ctzBig(check);
      check &= check - 1n;
      const rest = later & ~(1n << BigInt(v));
      if ((rows[v] & rest) !== rest) return false;
    }
  }
  return true;
}

/**
 * Exact split graph test via Hammer–Simeone degree-sequence characterization.
 */
function isSplit(g, ctx) {
  const n = g.n;
  if (n <= 3) return true;
  const degs = getDegrees(g, ctx).slice().sort((a, b) => b - a);
  let m = 0;
  for (let i = 0; i < n; i++) {
    if (degs[i] >= i) m = i + 1;
    else break;
  }
  let lhs = 0;
  for (let i = 0; i < m; i++) lhs += degs[i];
  let tail = 0;
  for (let i = m; i < n; i++) tail += degs[i];
  return lhs === m * (m - 1) + tail;
}

/**
 * Exact threshold graph test via repeated peeling of isolated or universal vertices.
 */
function isThreshold(g) {
  const n = g.n;
  const rows = rowsToBig(g);
  let rem = allBigMask(n);
  let cnt = n;
  while (rem !== 0n) {
    let found = -1;
    let scan = rem;
    while (scan !== 0n) {
      const u = ctzBig(scan);
      scan &= scan - 1n;
      const d = popcountBig(rows[u] & rem);
      if (d === 0 || d + 1 === cnt) {
        found = u;
        break;
      }
    }
    if (found === -1) return false;
    rem &= ~(1n << BigInt(found));
    cnt--;
  }
  return true;
}

/**
 * Exact cograph test: P4-free.
 */
function isCograph(g) {
  const n = g.n;
  if (n < 4) return true;
  const rows = rowsToBig(g);
  for (let b = 0; b < n; b++) {
    const nb = rows[b];
    const upB = ~((1n << BigInt(b + 1)) - 1n);
    let mask = nb & upB;
    while (mask !== 0n) {
      const c = ctzBig(mask);
      mask &= mask - 1n;
      const nc = rows[c];
      const onlyB = nb & ~nc & ~(1n << BigInt(c));
      const onlyC = nc & ~nb & ~(1n << BigInt(b));
      let ma = onlyB;
      while (ma !== 0n) {
        const a = ctzBig(ma);
        ma &= ma - 1n;
        if ((onlyC & ~rows[a]) !== 0n) return false;
      }
    }
  }
  return true;
}

// ---------------------------------------------------------------------------
// Exact Planarity (biconnected blocks + DMP algorithm)
// ---------------------------------------------------------------------------

function biconnectedBlocks(g) {
  const { n, adj } = g;
  const disc = new Int32Array(n);
  const low = new Int32Array(n);
  const parent = new Int32Array(n).fill(-1);
  let timer = 0;
  const edgeStack = [];
  const blocks = [];

  function dfs(u) {
    timer++;
    disc[u] = timer;
    low[u] = timer;
    let mLo = adj[2 * u];
    let mHi = adj[2 * u + 1];
    while (mLo !== 0 || mHi !== 0) {
      let v;
      if (mLo !== 0) {
        v = ctz32(mLo);
        mLo &= mLo - 1;
      } else {
        v = 32 + ctz32(mHi);
        mHi &= mHi - 1;
      }
      if (disc[v] === 0) {
        parent[v] = u;
        edgeStack.push([u, v]);
        dfs(v);
        if (low[v] < low[u]) low[u] = low[v];
        if (low[v] >= disc[u]) {
          const block = [];
          while (edgeStack.length > 0) {
            const e = edgeStack.pop();
            block.push(e);
            if (e[0] === u && e[1] === v) break;
          }
          blocks.push(block);
        }
      } else if (v !== parent[u] && disc[v] < disc[u]) {
        edgeStack.push([u, v]);
        if (disc[v] < low[u]) low[u] = disc[v];
      }
    }
  }

  for (let s = 0; s < n; s++) {
    if (disc[s] === 0) dfs(s);
  }
  return blocks;
}

function findInitialCycle(rows, n) {
  const state = new Uint8Array(n);
  const stack = [];

  function dfs(u, p) {
    state[u] = 1;
    stack.push(u);
    let m = rows[u];
    while (m !== 0n) {
      const v = ctzBig(m);
      m &= m - 1n;
      if (v === p) continue;
      if (state[v] === 1) {
        const idx = stack.indexOf(v);
        return stack.slice(idx);
      }
      if (state[v] === 0) {
        const res = dfs(v, u);
        if (res.length > 0) return res;
      }
    }
    stack.pop();
    state[u] = 2;
    return [];
  }

  for (let s = 0; s < n; s++) {
    if (state[s] === 0) {
      const c = dfs(s, -1);
      if (c.length > 0) return c;
    }
  }
  return [];
}

function extractAlphaPath(rows, frag) {
  if (frag.singleEdge !== null) return [frag.singleEdge[0], frag.singleEdge[1]];
  const { contacts, compVerts } = frag;
  const startContact = ctzBig(contacts);
  const targetContacts = contacts & ~(1n << BigInt(startContact));
  const parent = new Int32Array(rows.length).fill(-1);
  const queue = [];
  let head = 0;

  let m = rows[startContact] & compVerts;
  while (m !== 0n) {
    const v = ctzBig(m);
    m &= m - 1n;
    if (parent[v] === -1) {
      parent[v] = startContact;
      queue.push(v);
    }
  }

  while (head < queue.length) {
    const u = queue[head++];
    const hit = rows[u] & targetContacts;
    if (hit !== 0n) {
      const endContact = ctzBig(hit);
      const path = [endContact];
      let cur = u;
      while (cur !== startContact) {
        path.push(cur);
        cur = parent[cur];
      }
      path.push(startContact);
      path.reverse();
      return path;
    }
    let nbrs = rows[u] & compVerts;
    while (nbrs !== 0n) {
      const v = ctzBig(nbrs);
      nbrs &= nbrs - 1n;
      if (parent[v] === -1) {
        parent[v] = u;
        queue.push(v);
      }
    }
  }
  return [];
}

function isBlockPlanar(edges) {
  if (edges.length <= 8) return true;
  const map = new Map();
  let n = 0;
  for (let i = 0; i < edges.length; i++) {
    const [u, v] = edges[i];
    if (!map.has(u)) map.set(u, n++);
    if (!map.has(v)) map.set(v, n++);
  }
  const m = edges.length;
  if (n <= 4) return true;
  if (m > 3 * n - 6) return false;

  const rows = new Array(n).fill(0n);
  for (let i = 0; i < edges.length; i++) {
    const ru = map.get(edges[i][0]);
    const rv = map.get(edges[i][1]);
    rows[ru] |= 1n << BigInt(rv);
    rows[rv] |= 1n << BigInt(ru);
  }

  // Bipartite Euler bound shortcut: m <= 2n - 4
  const color = new Uint8Array(n);
  let isBip = true;
  const stack = [0];
  color[0] = 1;
  while (stack.length > 0 && isBip) {
    const u = stack.pop();
    const nc = 3 - color[u];
    let mask = rows[u];
    while (mask !== 0n) {
      const v = ctzBig(mask);
      mask &= mask - 1n;
      if (color[v] === 0) {
        color[v] = nc;
        stack.push(v);
      } else if (color[v] !== nc) {
        isBip = false;
        break;
      }
    }
  }
  if (isBip && m > 2 * n - 4) return false;

  const cycle = findInitialCycle(rows, n);
  if (cycle.length === 0) return true;

  let inH = 0n;
  const edgeInH = new Array(n).fill(0n);
  let embeddedEdges = 0;
  for (let i = 0; i < cycle.length; i++) {
    const u = cycle[i];
    const v = cycle[(i + 1) % cycle.length];
    inH |= 1n << BigInt(u);
    edgeInH[u] |= 1n << BigInt(v);
    edgeInH[v] |= 1n << BigInt(u);
    embeddedEdges++;
  }

  const faces = [cycle.slice(), cycle.slice().reverse()];
  const faceVerts = [inH, inH];
  const all = allBigMask(n);

  while (embeddedEdges < m) {
    const fragments = [];

    // (a) Single unembedded edges between vertices in H
    let hm = inH;
    while (hm !== 0n) {
      const u = ctzBig(hm);
      hm &= hm - 1n;
      const up = ~((1n << BigInt(u + 1)) - 1n);
      let rem = rows[u] & inH & ~edgeInH[u] & up;
      while (rem !== 0n) {
        const v = ctzBig(rem);
        rem &= rem - 1n;
        fragments.push({
          contacts: (1n << BigInt(u)) | (1n << BigInt(v)),
          singleEdge: [u, v],
          compVerts: 0n,
        });
      }
    }

    // (b) Connected components of G - V(H)
    let unvisited = all & ~inH;
    while (unvisited !== 0n) {
      const start = ctzBig(unvisited);
      let comp = 1n << BigInt(start);
      let frontier = comp;
      let contacts = 0n;
      unvisited &= ~comp;
      while (frontier !== 0n) {
        let next = 0n;
        let f = frontier;
        while (f !== 0n) {
          const u = ctzBig(f);
          f &= f - 1n;
          const nbrs = rows[u];
          contacts |= nbrs & inH;
          next |= nbrs;
        }
        next &= unvisited;
        comp |= next;
        unvisited &= ~next;
        frontier = next;
      }
      fragments.push({ contacts, singleEdge: null, compVerts: comp });
    }

    let bestFrag = 0;
    let bestFace = 0;
    let bestCount = Infinity;
    for (let fi = 0; fi < fragments.length; fi++) {
      const c = fragments[fi].contacts;
      let count = 0;
      let firstFace = 0;
      for (let fidx = 0; fidx < faceVerts.length; fidx++) {
        if ((c & faceVerts[fidx]) === c) {
          if (count === 0) firstFace = fidx;
          count++;
        }
      }
      if (count === 0) return false;
      if (count < bestCount) {
        bestCount = count;
        bestFrag = fi;
        bestFace = firstFace;
        if (count === 1) break;
      }
    }

    const path = extractAlphaPath(rows, fragments[bestFrag]);
    if (path.length < 2) return false;
    const a = path[0];
    const b = path[path.length - 1];

    const face = faces[bestFace];
    let posA = face.indexOf(a);
    let posB = face.indexOf(b);
    if (posA > posB) {
      const tmp = posA;
      posA = posB;
      posB = tmp;
      path.reverse();
    }

    for (let w = 0; w < path.length - 1; w++) {
      const u = path[w];
      const v = path[w + 1];
      inH |= 1n << BigInt(u);
      inH |= 1n << BigInt(v);
      edgeInH[u] |= 1n << BigInt(v);
      edgeInH[v] |= 1n << BigInt(u);
      embeddedEdges++;
    }

    const interior = path.slice(1, path.length - 1);
    const f1 = [];
    let m1 = 0n;
    for (let i = posA; i <= posB; i++) {
      f1.push(face[i]);
      m1 |= 1n << BigInt(face[i]);
    }
    for (let i = interior.length - 1; i >= 0; i--) {
      f1.push(interior[i]);
      m1 |= 1n << BigInt(interior[i]);
    }

    const f2 = [];
    let m2 = 0n;
    for (let i = posB; i < face.length; i++) {
      f2.push(face[i]);
      m2 |= 1n << BigInt(face[i]);
    }
    for (let i = 0; i <= posA; i++) {
      f2.push(face[i]);
      m2 |= 1n << BigInt(face[i]);
    }
    for (let i = 0; i < interior.length; i++) {
      f2.push(interior[i]);
      m2 |= 1n << BigInt(interior[i]);
    }

    faces[bestFace] = f1;
    faceVerts[bestFace] = m1;
    faces.push(f2);
    faceVerts.push(m2);
  }
  return true;
}

function getIsPlanar(g, ctx) {
  if (ctx && ctx._isPlanar !== undefined) return ctx._isPlanar;
  const n = g.n;
  let res;
  if (n <= 4) {
    res = true;
  } else if (getEdgeCount(g, ctx) > 3 * n - 6) {
    res = false;
  } else {
    res = true;
    const blocks = biconnectedBlocks(g);
    for (let i = 0; i < blocks.length; i++) {
      if (!isBlockPlanar(blocks[i])) {
        res = false;
        break;
      }
    }
  }
  if (ctx) ctx._isPlanar = res;
  return res;
}

// ---------------------------------------------------------------------------
// Exact Hamiltonicity & Traceability
// ---------------------------------------------------------------------------

function isSubsetConnectedBig(rows, mask) {
  if (mask === 0n) return true;
  const start = ctzBig(mask);
  let visited = 1n << BigInt(start);
  let frontier = visited;
  while (frontier !== 0n) {
    let next = 0n;
    let f = frontier;
    while (f !== 0n) {
      const u = ctzBig(f);
      f &= f - 1n;
      next |= rows[u];
    }
    next &= mask & ~visited;
    visited |= next;
    frontier = next;
  }
  return visited === mask;
}

function getIsHamiltonian(g, ctx) {
  if (ctx && ctx._isHam !== undefined) return ctx._isHam;
  const n = g.n;
  if (n < 3 || !isConnected(g, ctx)) {
    if (ctx) ctx._isHam = false;
    return false;
  }
  const rows = rowsToBig(g);
  const degs = getDegrees(g, ctx);
  let start = 0;
  let minDeg = degs[0];
  for (let v = 0; v < n; v++) {
    if (degs[v] < 2) {
      if (ctx) ctx._isHam = false;
      return false;
    }
    if (degs[v] < minDeg) {
      minDeg = degs[v];
      start = v;
    }
  }
  const all = allBigMask(n);
  const startBit = 1n << BigInt(start);
  const path = [start];

  function dfs(visited) {
    const u = path[path.length - 1];
    if (path.length === n) {
      return ((rows[u] >> BigInt(start)) & 1n) === 1n;
    }
    const unvis = all & ~visited;
    const rowU = rows[u];
    const rowStart = rows[start];
    if ((rowStart & unvis) === 0n) return false;

    let forcedNext = -1;
    let forcedLast = -1;
    let unvisCount = 0;
    let scan = unvis;
    while (scan !== 0n) {
      const v = ctzBig(scan);
      scan &= scan - 1n;
      unvisCount++;
      const vb = BigInt(v);
      const unvisDeg = popcountBig(rows[v] & unvis);
      const adjU = Number((rowU >> vb) & 1n);
      const adjS = Number((rowStart >> vb) & 1n);
      const total = unvisDeg + adjU + adjS;
      if (total < 2) return false;
      if (total === 2 && adjU === 1) {
        if (forcedNext !== -1 && forcedNext !== v) return false;
        forcedNext = v;
      }
      if (total === 2 && adjS === 1) {
        if (forcedLast !== -1 && forcedLast !== v) return false;
        forcedLast = v;
      }
    }

    if (!isSubsetConnectedBig(rows, unvis)) return false;

    if (forcedNext !== -1) {
      if (unvisCount > 1 && forcedLast === forcedNext) return false;
      path.push(forcedNext);
      const ok = dfs(visited | (1n << BigInt(forcedNext)));
      path.pop();
      return ok;
    }

    let candMask = rowU & unvis;
    if (candMask === 0n) return false;
    const cands = [];
    while (candMask !== 0n) {
      const v = ctzBig(candMask);
      candMask &= candMask - 1n;
      cands.push([popcountBig(rows[v] & unvis), v]);
    }
    cands.sort((a, b) => a[0] - b[0] || a[1] - b[1]);

    for (let i = 0; i < cands.length; i++) {
      const v = cands[i][1];
      path.push(v);
      if (dfs(visited | (1n << BigInt(v)))) {
        path.pop();
        return true;
      }
      path.pop();
    }
    return false;
  }

  const res = dfs(startBit);
  if (ctx) ctx._isHam = res;
  return res;
}

function getIsTraceable(g, ctx) {
  if (ctx && ctx._isTraceable !== undefined) return ctx._isTraceable;
  const n = g.n;
  let res;
  if (n <= 1) {
    res = true;
  } else if (n === 2) {
    res = getEdgeCount(g, ctx) === 1;
  } else if (!isConnected(g, ctx)) {
    res = false;
  } else if (getIsHamiltonian(g, ctx)) {
    res = true;
  } else {
    const rows = rowsToBig(g);
    const all = allBigMask(n);

    function dfs(u, visited) {
      if (visited === all) return true;
      const unvis = all & ~visited;
      if (!isSubsetConnectedBig(rows, unvis)) return false;
      let mask = rows[u] & unvis;
      while (mask !== 0n) {
        const v = ctzBig(mask);
        mask &= mask - 1n;
        if (dfs(v, visited | (1n << BigInt(v)))) return true;
      }
      return false;
    }

    res = false;
    for (let s = 0; s < n; s++) {
      if (dfs(s, 1n << BigInt(s))) {
        res = true;
        break;
      }
    }
  }
  if (ctx) ctx._isTraceable = res;
  return res;
}

// ---------------------------------------------------------------------------
// Exact Self-Complementarity
// ---------------------------------------------------------------------------

function isSelfComplementary(g, ctx) {
  const n = g.n;
  if (n <= 1) return true;
  if (n % 4 !== 0 && n % 4 !== 1) return false;
  const maxM = (n * (n - 1)) / 2;
  if (getEdgeCount(g, ctx) * 2 !== maxM) return false;

  const degG = getDegrees(g, ctx);
  const sg = degG.slice().sort((a, b) => a - b);
  const degC = degG.map((d) => n - 1 - d);
  const sc = degC.slice().sort((a, b) => a - b);
  for (let i = 0; i < n; i++) {
    if (sg[i] !== sc[i]) return false;
  }

  const rows = rowsToBig(g);
  const all = allBigMask(n);
  const comp = new Array(n);
  for (let u = 0; u < n; u++) {
    comp[u] = all & ~rows[u] & ~(1n << BigInt(u));
  }
  const map = new Int32Array(n).fill(-1);
  const used = new Uint8Array(n);

  function bt(u) {
    if (u === n) return true;
    const du = degG[u];
    for (let v = 0; v < n; v++) {
      if (used[v] || du !== degC[v]) continue;
      let ok = true;
      for (let prev = 0; prev < u; prev++) {
        const adjG = ((rows[u] >> BigInt(prev)) & 1n) === 1n;
        const adjC = ((comp[v] >> BigInt(map[prev])) & 1n) === 1n;
        if (adjG !== adjC) {
          ok = false;
          break;
        }
      }
      if (ok) {
        map[u] = v;
        used[v] = 1;
        if (bt(u + 1)) return true;
        used[v] = 0;
        map[u] = -1;
      }
    }
    return false;
  }

  return bt(0);
}

// ---------------------------------------------------------------------------
// Public Evaluators
// ---------------------------------------------------------------------------

/**
 * Evaluate a numeric structural property by name on `g`.
 * Returns `null` for unknown property names or undefined metrics (e.g. diameter of a disconnected graph).
 */
export function evalStructuralNum(g, name, ctx) {
  const n = g.n;
  switch (name) {
    case 'order':
      return n;
    case 'size':
      return getEdgeCount(g, ctx);
    case 'density':
      return n <= 1 ? 0 : (2 * getEdgeCount(g, ctx)) / (n * (n - 1));
    case 'min_degree': {
      if (n === 0) return 0;
      const degs = getDegrees(g, ctx);
      let mn = degs[0];
      for (let i = 1; i < n; i++) if (degs[i] < mn) mn = degs[i];
      return mn;
    }
    case 'max_degree': {
      if (n === 0) return 0;
      const degs = getDegrees(g, ctx);
      let mx = degs[0];
      for (let i = 1; i < n; i++) if (degs[i] > mx) mx = degs[i];
      return mx;
    }
    case 'degree_span': {
      if (n === 0) return 0;
      const degs = getDegrees(g, ctx);
      let mn = degs[0];
      let mx = degs[0];
      for (let i = 1; i < n; i++) {
        if (degs[i] < mn) mn = degs[i];
        if (degs[i] > mx) mx = degs[i];
      }
      return mx - mn;
    }
    case 'degree_sum':
      return 2 * getEdgeCount(g, ctx);
    case 'degree_variance': {
      if (n === 0) return 0;
      const degs = getDegrees(g, ctx);
      const mean = (2 * getEdgeCount(g, ctx)) / n;
      let sumSq = 0;
      for (let i = 0; i < n; i++) {
        const diff = degs[i] - mean;
        sumSq += diff * diff;
      }
      return sumSq / n;
    }
    case 'num_leaves': {
      const degs = getDegrees(g, ctx);
      let c = 0;
      for (let i = 0; i < n; i++) if (degs[i] === 1) c++;
      return c;
    }
    case 'num_isolated': {
      const degs = getDegrees(g, ctx);
      let c = 0;
      for (let i = 0; i < n; i++) if (degs[i] === 0) c++;
      return c;
    }
    case 'num_universal': {
      if (n === 0) return 0;
      const degs = getDegrees(g, ctx);
      let c = 0;
      for (let i = 0; i < n; i++) if (degs[i] + 1 === n) c++;
      return c;
    }
    case 'num_bridges':
      return getBridgesAndAP(g, ctx).bridges;
    case 'num_articulation_points':
      return getBridgesAndAP(g, ctx).ap;
    case 'num_components':
      return getComponentSizes(g, ctx).length;
    case 'largest_component': {
      const sizes = getComponentSizes(g, ctx);
      let mx = 0;
      for (let i = 0; i < sizes.length; i++) if (sizes[i] > mx) mx = sizes[i];
      return mx;
    }
    case 'radius': {
      const ds = getDistanceStats(g, ctx);
      return ds ? ds.radius : null;
    }
    case 'diameter': {
      const ds = getDistanceStats(g, ctx);
      return ds ? ds.diameter : null;
    }
    case 'wiener_index': {
      const ds = getDistanceStats(g, ctx);
      return ds ? ds.wiener : null;
    }
    case 'avg_distance': {
      const ds = getDistanceStats(g, ctx);
      return ds ? ds.avg : null;
    }
    case 'girth':
      return getGirth(g, ctx);
    case 'num_triangles':
      return getNumTriangles(g, ctx);
    case 'num_c4':
      return getNumC4(g, ctx);
    case 'num_claws':
      return getNumClaws(g, ctx);
    case 'num_k4':
      return getNumK4(g, ctx);
    case 'num_p3_induced':
      return getNumP3Induced(g, ctx);
    case 'degeneracy':
      return getDegeneracy(g, ctx);
    default:
      return null;
  }
}

/**
 * Evaluate a boolean structural class property by name on `g`.
 * Returns `null` for unknown property names.
 */
export function evalStructuralBool(g, name, ctx) {
  const n = g.n;
  switch (name) {
    case 'is_empty':
      return getEdgeCount(g, ctx) === 0;
    case 'is_complete':
      return getEdgeCount(g, ctx) === (n * Math.max(0, n - 1)) / 2;
    case 'is_tree':
      return n >= 1 && isConnected(g, ctx) && getEdgeCount(g, ctx) + 1 === n;
    case 'is_forest':
      return getEdgeCount(g, ctx) + getComponentSizes(g, ctx).length === n;
    case 'is_connected':
      return isConnected(g, ctx);
    case 'is_biconnected':
      return isBiconnected(g, ctx);
    case 'is_bridgeless':
      return isBridgeless(g, ctx);
    case 'is_eulerian': {
      const degs = getDegrees(g, ctx);
      for (let i = 0; i < n; i++) if ((degs[i] & 1) !== 0) return false;
      return nonIsolatedSingleComponent(g, ctx);
    }
    case 'is_semi_eulerian': {
      const degs = getDegrees(g, ctx);
      let odd = 0;
      for (let i = 0; i < n; i++) if ((degs[i] & 1) === 1) odd++;
      return odd === 2 && nonIsolatedSingleComponent(g, ctx);
    }
    case 'is_regular': {
      if (n === 0) return true;
      const degs = getDegrees(g, ctx);
      const d0 = degs[0];
      for (let i = 1; i < n; i++) if (degs[i] !== d0) return false;
      return true;
    }
    case 'is_cubic': {
      if (n === 0) return false;
      const degs = getDegrees(g, ctx);
      for (let i = 0; i < n; i++) if (degs[i] !== 3) return false;
      return true;
    }
    case 'is_quartic': {
      if (n === 0) return false;
      const degs = getDegrees(g, ctx);
      for (let i = 0; i < n; i++) if (degs[i] !== 4) return false;
      return true;
    }
    case 'is_bipartite':
      return getBipartiteColoring(g, ctx) !== null;
    case 'is_complete_bipartite':
      return isCompleteBipartite(g, ctx);
    case 'is_triangle_free':
      return getNumTriangles(g, ctx) === 0;
    case 'is_c4_free':
      return getNumC4(g, ctx) === 0;
    case 'is_claw_free':
      return getNumClaws(g, ctx) === 0;
    case 'is_chordal':
      return isChordal(g);
    case 'is_split':
      return isSplit(g, ctx);
    case 'is_threshold':
      return isThreshold(g);
    case 'is_cograph':
      return isCograph(g);
    case 'is_planar':
      return getIsPlanar(g, ctx);
    case 'is_hamiltonian':
      return getIsHamiltonian(g, ctx);
    case 'is_traceable':
      return getIsTraceable(g, ctx);
    case 'is_self_complementary':
      return isSelfComplementary(g, ctx);
    default:
      return null;
  }
}

/**
 * Evaluate all 51 structural properties on `g` and return a plain object mapping
 * each property ID to its exact value. Shares lazy caches through `ctx`.
 */
export function evalStructuralAll(g, ctx) {
  const cache = ctx || {};
  const out = {};
  for (let i = 0; i < STRUCTURAL_CATALOG.length; i++) {
    const entry = STRUCTURAL_CATALOG[i];
    out[entry.id] = entry.kind === 'num'
      ? evalStructuralNum(g, entry.id, cache)
      : evalStructuralBool(g, entry.id, cache);
  }
  return out;
}
