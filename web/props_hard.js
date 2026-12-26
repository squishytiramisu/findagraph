/**
 * findagraph — Exact NP-hard, matching/covering, coloring, domination,
 * connectivity, planarity, and forbidden-subgraph graph properties.
 *
 * Ports all 34 `HARD_PROPERTIES` from `src/props_hard.rs` with exact
 * mathematical semantics for `web/engine.js` graphs `{ n, adj: Uint32Array(2*n) }`.
 *
 * Pure ES module. Zero external dependencies.
 */

// ---------------------------------------------------------------------------
// Metadata catalog (34 properties: 18 numeric, 16 boolean)
// ---------------------------------------------------------------------------

export const HARD_CATALOG = [
  // Cliques & Independence (5)
  {
    id: 'clique_number',
    label: 'Clique Number ω(G)',
    category: 'hard',
    kind: 'num',
    group: 'Cliques & Independence',
    desc: 'Size of the largest complete subgraph (clique) in G.',
  },
  {
    id: 'independence_number',
    label: 'Independence Number α(G)',
    category: 'hard',
    kind: 'num',
    group: 'Cliques & Independence',
    desc: 'Size of the largest pairwise non-adjacent vertex set in G.',
  },
  {
    id: 'independence_ratio',
    label: 'Independence Ratio α/n',
    category: 'hard',
    kind: 'num',
    group: 'Cliques & Independence',
    desc: 'Ratio of independence number α(G) to vertex count n.',
  },
  {
    id: 'complement_clique_number',
    label: 'Complement Clique ω(Ḡ)',
    category: 'hard',
    kind: 'num',
    group: 'Cliques & Independence',
    desc: 'Clique number of the complement graph Ḡ, equal to α(G).',
  },
  {
    id: 'complement_independence_number',
    label: 'Complement Indep. α(Ḡ)',
    category: 'hard',
    kind: 'num',
    group: 'Cliques & Independence',
    desc: 'Independence number of the complement graph Ḡ, equal to ω(G).',
  },

  // Coloring (8)
  {
    id: 'chromatic_number',
    label: 'Chromatic Number χ(G)',
    category: 'hard',
    kind: 'num',
    group: 'Coloring',
    desc: 'Minimum number of colors needed for a proper vertex coloring.',
  },
  {
    id: 'chromatic_index',
    label: "Chromatic Index χ'(G)",
    category: 'hard',
    kind: 'num',
    group: 'Coloring',
    desc: 'Minimum edge colors (Δ or Δ+1 by Vizing’s theorem).',
  },
  {
    id: 'complement_chromatic_number',
    label: 'Complement Chromatic χ(Ḡ)',
    category: 'hard',
    kind: 'num',
    group: 'Coloring',
    desc: 'Chromatic number of the complement graph Ḡ.',
  },
  {
    id: 'nordhaus_gaddum_sum',
    label: 'Nordhaus–Gaddum Sum',
    category: 'hard',
    kind: 'num',
    group: 'Coloring',
    desc: 'Sum of chromatic numbers χ(G) + χ(Ḡ).',
  },
  {
    id: 'nordhaus_gaddum_prod',
    label: 'Nordhaus–Gaddum Product',
    category: 'hard',
    kind: 'num',
    group: 'Coloring',
    desc: 'Product of chromatic numbers χ(G) · χ(Ḡ).',
  },
  {
    id: 'is_class_1',
    label: 'Vizing Class 1',
    category: 'hard',
    kind: 'bool',
    group: 'Coloring',
    desc: "True iff chromatic index equals maximum degree: χ'(G) = Δ(G).",
  },
  {
    id: 'is_class_2',
    label: 'Vizing Class 2',
    category: 'hard',
    kind: 'bool',
    group: 'Coloring',
    desc: "True iff Δ(G) > 0 and chromatic index χ'(G) = Δ(G) + 1.",
  },
  {
    id: 'is_snark',
    label: 'Snark',
    category: 'hard',
    kind: 'bool',
    group: 'Coloring',
    desc: "True iff G is cubic (n≥4), bridgeless, and χ'(G) = 4.",
  },

  // Matching & Cover (5)
  {
    id: 'max_matching_size',
    label: 'Max Matching ν(G)',
    category: 'hard',
    kind: 'num',
    group: 'Matching & Cover',
    desc: 'Maximum number of pairwise vertex-disjoint edges.',
  },
  {
    id: 'min_vertex_cover_size',
    label: 'Min Vertex Cover τ(G)',
    category: 'hard',
    kind: 'num',
    group: 'Matching & Cover',
    desc: 'Minimum vertices covering every edge (n − α(G)).',
  },
  {
    id: 'min_edge_cover_size',
    label: 'Min Edge Cover ρ(G)',
    category: 'hard',
    kind: 'num',
    group: 'Matching & Cover',
    desc: 'Minimum edges covering all vertices (n − ν(G); null if isolated vertex).',
  },
  {
    id: 'matching_deficiency',
    label: 'Matching Deficiency',
    category: 'hard',
    kind: 'num',
    group: 'Matching & Cover',
    desc: 'Number of unmatched vertices in a maximum matching: n − 2ν(G).',
  },
  {
    id: 'has_perfect_matching',
    label: 'Has Perfect Matching',
    category: 'hard',
    kind: 'bool',
    group: 'Matching & Cover',
    desc: 'True iff n is even and 2ν(G) = n.',
  },

  // Domination (1)
  {
    id: 'domination_number',
    label: 'Domination Number γ(G)',
    category: 'hard',
    kind: 'num',
    group: 'Domination',
    desc: 'Minimum vertex set whose closed neighborhood is all of V(G).',
  },

  // Connectivity & Cuts (3)
  {
    id: 'vertex_connectivity',
    label: 'Vertex Connectivity κ(G)',
    category: 'hard',
    kind: 'num',
    group: 'Connectivity & Cuts',
    desc: 'Minimum vertices whose removal disconnects G (or leaves ≤1 vertex).',
  },
  {
    id: 'edge_connectivity',
    label: 'Edge Connectivity λ(G)',
    category: 'hard',
    kind: 'num',
    group: 'Connectivity & Cuts',
    desc: 'Minimum edges whose removal disconnects G.',
  },
  {
    id: 'feedback_vertex_set_size',
    label: 'Feedback Vertex Set',
    category: 'hard',
    kind: 'num',
    group: 'Connectivity & Cuts',
    desc: 'Minimum vertices whose removal makes G acyclic (a forest).',
  },

  // Planarity & Topology (4)
  {
    id: 'is_outerplanar',
    label: 'Outerplanar',
    category: 'hard',
    kind: 'bool',
    group: 'Planarity & Topology',
    desc: 'True iff G + K₁ is planar (all vertices can lie on outer face).',
  },
  {
    id: 'is_series_parallel',
    label: 'Series-Parallel',
    category: 'hard',
    kind: 'bool',
    group: 'Planarity & Topology',
    desc: 'True iff G is K₄-minor-free (reducible by degree ≤ 2 suppression).',
  },
  {
    id: 'is_k5_subgraph_free',
    label: 'K₅-Subgraph-Free',
    category: 'hard',
    kind: 'bool',
    group: 'Planarity & Topology',
    desc: 'True iff G contains no K₅ clique (ω(G) < 5).',
  },
  {
    id: 'is_k33_subgraph_free',
    label: 'K₃,₃-Subgraph-Free',
    category: 'hard',
    kind: 'bool',
    group: 'Planarity & Topology',
    desc: 'True iff G contains no K₃,₃ complete bipartite subgraph.',
  },

  // Forbidden & Structural (8)
  {
    id: 'is_diamond_free',
    label: 'Diamond-Free',
    category: 'hard',
    kind: 'bool',
    group: 'Forbidden & Structural',
    desc: 'True iff G has no induced diamond (K₄ − e).',
  },
  {
    id: 'is_bull_free',
    label: 'Bull-Free',
    category: 'hard',
    kind: 'bool',
    group: 'Forbidden & Structural',
    desc: 'True iff G has no induced bull graph.',
  },
  {
    id: 'is_paw_free',
    label: 'Paw-Free',
    category: 'hard',
    kind: 'bool',
    group: 'Forbidden & Structural',
    desc: 'True iff G has no induced paw (triangle with pendant edge).',
  },
  {
    id: 'is_c5_free',
    label: 'C₅-Free',
    category: 'hard',
    kind: 'bool',
    group: 'Forbidden & Structural',
    desc: 'True iff G has no induced 5-cycle.',
  },
  {
    id: 'is_p4_free',
    label: 'P₄-Free (Cograph)',
    category: 'hard',
    kind: 'bool',
    group: 'Forbidden & Structural',
    desc: 'True iff G has no induced path on 4 vertices.',
  },
  {
    id: 'is_gem_free',
    label: 'Gem-Free',
    category: 'hard',
    kind: 'bool',
    group: 'Forbidden & Structural',
    desc: 'True iff G has no induced gem (P₄ joined to a universal vertex).',
  },
  {
    id: 'is_co_bipartite',
    label: 'Co-Bipartite',
    category: 'hard',
    kind: 'bool',
    group: 'Forbidden & Structural',
    desc: 'True iff the complement graph Ḡ is bipartite.',
  },
  {
    id: 'is_perfect_small',
    label: 'Perfect',
    category: 'hard',
    kind: 'bool',
    group: 'Forbidden & Structural',
    desc: 'χ = ω in every induced subgraph; equivalently, no odd hole or odd antihole.',
  },
];

// ---------------------------------------------------------------------------
// Bit-manipulation helpers (64-bit rows stored as BigInt or lo/hi Uint32)
// ---------------------------------------------------------------------------

const DEFAULT_STEP_BUDGET = 400000;

function popcount32(x) {
  x = x - ((x >>> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function ctz32(x) {
  return 31 - Math.clz32(x & -x);
}

function popcountBig(x) {
  let c = 0;
  let v = x;
  while (v !== 0n) {
    v &= v - 1n;
    c++;
  }
  return c;
}

function ctzBig(x) {
  const low = Number(x & 0xffffffffn) >>> 0;
  if (low !== 0) return ctz32(low);
  const hi = Number((x >> 32n) & 0xffffffffn) >>> 0;
  if (hi !== 0) return 32 + ctz32(hi);
  // Fallback for > 64 bits (e.g. apex graph at n = 64 -> 65 vertices).
  let shift = 64;
  let v = x >> 64n;
  while (v !== 0n) {
    const w = Number(v & 0xffffffffn) >>> 0;
    if (w !== 0) return shift + ctz32(w);
    v >>= 32n;
    shift += 32;
  }
  return -1;
}

function allMaskBig(n) {
  return n <= 0 ? 0n : (1n << BigInt(n)) - 1n;
}

function rowToBig(adj, u) {
  const lo = BigInt(adj[2 * u] >>> 0);
  const hi = BigInt(adj[2 * u + 1] >>> 0);
  return lo | (hi << 32n);
}

function getRowsBig(g) {
  const n = g.n;
  const rows = new Array(n);
  for (let u = 0; u < n; u++) {
    rows[u] = rowToBig(g.adj, u);
  }
  return rows;
}

function getDegrees(g) {
  const n = g.n;
  const deg = new Int32Array(n);
  for (let u = 0; u < n; u++) {
    deg[u] = popcount32(g.adj[2 * u]) + popcount32(g.adj[2 * u + 1]);
  }
  return deg;
}

function getEdgeCount(g) {
  let sum = 0;
  for (let i = 0; i < g.adj.length; i++) sum += popcount32(g.adj[i]);
  return sum >>> 1;
}

function getEdgeList(g) {
  const edges = [];
  const n = g.n;
  for (let u = 0; u < n; u++) {
    let lo = g.adj[2 * u];
    while (lo !== 0) {
      const v = ctz32(lo);
      if (v > u) edges.push([u, v]);
      lo &= lo - 1;
    }
    let hi = g.adj[2 * u + 1];
    while (hi !== 0) {
      const v = 32 + ctz32(hi);
      if (v > u) edges.push([u, v]);
      hi &= hi - 1;
    }
  }
  return edges;
}

function complementGraph(g) {
  const n = g.n;
  const adj = new Uint32Array(2 * n);
  const allLo = n >= 32 ? 0xffffffff : ((1 << n) - 1) >>> 0;
  const allHi = n >= 64 ? 0xffffffff : n > 32 ? ((1 << (n - 32)) - 1) >>> 0 : 0;
  for (let u = 0; u < n; u++) {
    let lo = (~g.adj[2 * u]) & allLo;
    let hi = (~g.adj[2 * u + 1]) & allHi;
    if (u < 32) lo &= ~(1 << u);
    else hi &= ~(1 << (u - 32));
    adj[2 * u] = lo >>> 0;
    adj[2 * u + 1] = hi >>> 0;
  }
  return { n, adj };
}

function isConnectedBig(rows, n, removed = 0n) {
  const alive = allMaskBig(n) & ~removed;
  if (alive === 0n) return true;
  const start = ctzBig(alive);
  let visited = 1n << BigInt(start);
  let frontier = visited;
  while (frontier !== 0n) {
    let next = 0n;
    let f = frontier;
    while (f !== 0n) {
      const u = ctzBig(f);
      next |= rows[u];
      f &= f - 1n;
    }
    next &= alive & ~visited;
    visited |= next;
    frontier = next;
  }
  return visited === alive;
}

function isBipartiteBig(rows, n) {
  const color = new Uint8Array(n);
  const stack = [];
  for (let s = 0; s < n; s++) {
    if (color[s] !== 0) continue;
    color[s] = 1;
    stack.push(s);
    while (stack.length > 0) {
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
          return false;
        }
      }
    }
  }
  return true;
}

function makeBudget(maxSteps = DEFAULT_STEP_BUDGET) {
  return { steps: 0, maxSteps, exceeded: false };
}

// ---------------------------------------------------------------------------
// Fast 32-bit vs BigInt helpers for small n <= 32
// ---------------------------------------------------------------------------

function extractRows32(g) {
  const n = g.n;
  const r = new Int32Array(n);
  for (let u = 0; u < n; u++) r[u] = g.adj[2 * u] | 0;
  return r;
}

// ---------------------------------------------------------------------------
// Cliques & Independence
// ---------------------------------------------------------------------------

function hasCliqueOfSize(g, rows, m, k) {
  const n = g.n;
  if (k <= 0) return true;
  if (k > n) return false;
  if (k === 1) return n >= 1;
  if (k === 2) return m > 0;
  if (k === 3) {
    for (let u = 0; u < n; u++) {
      let nbrs = rows[u] & (~0n << BigInt(u + 1));
      while (nbrs !== 0n) {
        const v = ctzBig(nbrs);
        if ((rows[u] & rows[v]) !== 0n) return true;
        nbrs &= nbrs - 1n;
      }
    }
    return false;
  }
  const budget = makeBudget();
  if (n <= 32) {
    const r32 = extractRows32(g);
    const all32 = n === 32 ? -1 : (1 << n) - 1;
    const found = searchClique32(r32, all32, k, budget);
    return budget.exceeded ? null : found;
  }
  const found = searchCliqueBig(rows, allMaskBig(n), k, budget);
  return budget.exceeded ? null : found;
}

function searchClique32(r32, cand, needed, budget) {
  if (needed === 0) return true;
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return false;
  }
  while (popcount32(cand) >= needed) {
    const v = ctz32(cand);
    cand &= ~(1 << v);
    if (needed === 1) return true;
    const next = cand & r32[v];
    if (popcount32(next) >= needed - 1 && searchClique32(r32, next, needed - 1, budget)) {
      return true;
    }
    if (budget.exceeded) return false;
  }
  return false;
}

function searchCliqueBig(rows, cand, needed, budget) {
  if (needed === 0) return true;
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return false;
  }
  while (popcountBig(cand) >= needed) {
    const v = ctzBig(cand);
    cand &= ~(1n << BigInt(v));
    if (needed === 1) return true;
    const next = cand & rows[v];
    if (popcountBig(next) >= needed - 1 && searchCliqueBig(rows, next, needed - 1, budget)) {
      return true;
    }
    if (budget.exceeded) return false;
  }
  return false;
}

function computeCliqueNumber(g, rows, m) {
  const n = g.n;
  if (n === 0) return 0;
  if (m === 0) return 1;
  const budget = makeBudget();
  const state = { best: 2 };
  if (n <= 32) {
    const r32 = extractRows32(g);
    const all32 = n === 32 ? -1 : (1 << n) - 1;
    // Greedy lower bound by degeneracy ordering gives a tight initial best.
    maxClique32(r32, all32, 0, state, budget);
    return budget.exceeded ? null : state.best;
  }
  maxCliqueBig(rows, allMaskBig(n), 0, state, budget);
  return budget.exceeded ? null : state.best;
}

function maxClique32(r32, cand, size, state, budget) {
  if (cand === 0) {
    if (size > state.best) state.best = size;
    return;
  }
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return;
  }
  // Color-based upper bound for fast pruning (Tomita-style).
  const verts = [];
  let c = cand;
  while (c !== 0) {
    const v = ctz32(c);
    verts.push(v);
    c &= c - 1;
  }
  const order = new Int32Array(verts.length);
  const colors = new Int32Array(verts.length);
  let remaining = cand;
  let color = 0;
  let idx = 0;
  while (remaining !== 0) {
    color++;
    let avail = remaining;
    while (avail !== 0) {
      const v = ctz32(avail);
      const bit = 1 << v;
      order[idx] = v;
      colors[idx] = color;
      idx++;
      remaining &= ~bit;
      avail &= ~bit & ~r32[v];
    }
  }
  for (let i = idx - 1; i >= 0; i--) {
    if (size + colors[i] <= state.best) return;
    const v = order[i];
    const next = cand & r32[v];
    if (next === 0) {
      if (size + 1 > state.best) state.best = size + 1;
    } else {
      maxClique32(r32, next, size + 1, state, budget);
      if (budget.exceeded) return;
    }
    cand &= ~(1 << v);
  }
}

function maxCliqueBig(rows, cand, size, state, budget) {
  if (cand === 0n) {
    if (size > state.best) state.best = size;
    return;
  }
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return;
  }
  const order = [];
  const colors = [];
  let remaining = cand;
  let color = 0;
  while (remaining !== 0n) {
    color++;
    let avail = remaining;
    while (avail !== 0n) {
      const v = ctzBig(avail);
      const bit = 1n << BigInt(v);
      order.push(v);
      colors.push(color);
      remaining &= ~bit;
      avail &= ~bit & ~rows[v];
    }
  }
  for (let i = order.length - 1; i >= 0; i--) {
    if (size + colors[i] <= state.best) return;
    const v = order[i];
    const next = cand & rows[v];
    if (next === 0n) {
      if (size + 1 > state.best) state.best = size + 1;
    } else {
      maxCliqueBig(rows, next, size + 1, state, budget);
      if (budget.exceeded) return;
    }
    cand &= ~(1n << BigInt(v));
  }
}

// ---------------------------------------------------------------------------
// Vertex coloring (DSATUR backtracking)
// ---------------------------------------------------------------------------

function isKColorable(g, rows, deg, m, k) {
  const n = g.n;
  if (n === 0) return true;
  if (k <= 0) return false;
  if (k === 1) return m === 0;
  if (k >= n) return true;
  if (k === 2) return isBipartiteBig(rows, n);

  const budget = makeBudget();
  if (n <= 32) {
    const r32 = extractRows32(g);
    const all32 = n === 32 ? -1 : (1 << n) - 1;
    const sat = new Int32Array(n);
    const ok = dsatur32(r32, deg, k, all32, 0, sat, budget);
    return budget.exceeded ? null : ok;
  }
  const sat = new Array(n).fill(0n);
  const ok = dsaturBig(rows, deg, k, allMaskBig(n), 0, sat, budget);
  return budget.exceeded ? null : ok;
}

function dsatur32(r32, deg, k, uncolored, numUsed, sat, budget) {
  if (uncolored === 0) return true;
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return false;
  }
  let bestU = -1;
  let bestSat = -1;
  let bestDeg = -1;
  let rem = uncolored;
  while (rem !== 0) {
    const u = ctz32(rem);
    const s = popcount32(sat[u]);
    const d = deg[u];
    if (s > bestSat || (s === bestSat && d > bestDeg)) {
      bestU = u;
      bestSat = s;
      bestDeg = d;
    }
    rem &= rem - 1;
  }
  if (bestSat >= k) return false;

  const nextUncolored = uncolored & ~(1 << bestU);
  const maxC = Math.min(numUsed, k - 1);
  const forbidden = sat[bestU];

  for (let c = 0; c <= maxC; c++) {
    const bit = 1 << c;
    if ((forbidden & bit) !== 0) continue;

    let changed = 0;
    let nbrs = r32[bestU] & nextUncolored;
    while (nbrs !== 0) {
      const v = ctz32(nbrs);
      if ((sat[v] & bit) === 0) {
        sat[v] |= bit;
        changed |= 1 << v;
      }
      nbrs &= nbrs - 1;
    }

    const nextUsed = c === numUsed ? numUsed + 1 : numUsed;
    if (dsatur32(r32, deg, k, nextUncolored, nextUsed, sat, budget)) return true;

    let ch = changed;
    while (ch !== 0) {
      const v = ctz32(ch);
      sat[v] &= ~bit;
      ch &= ch - 1;
    }
    if (budget.exceeded) return false;
  }
  return false;
}

function dsaturBig(rows, deg, k, uncolored, numUsed, sat, budget) {
  if (uncolored === 0n) return true;
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return false;
  }
  let bestU = -1;
  let bestSat = -1;
  let bestDeg = -1;
  let rem = uncolored;
  while (rem !== 0n) {
    const u = ctzBig(rem);
    const s = popcountBig(sat[u]);
    const d = deg[u];
    if (s > bestSat || (s === bestSat && d > bestDeg)) {
      bestU = u;
      bestSat = s;
      bestDeg = d;
    }
    rem &= rem - 1n;
  }
  if (bestSat >= k) return false;

  const nextUncolored = uncolored & ~(1n << BigInt(bestU));
  const maxC = Math.min(numUsed, k - 1);
  const forbidden = sat[bestU];

  for (let c = 0; c <= maxC; c++) {
    const bit = 1n << BigInt(c);
    if ((forbidden & bit) !== 0n) continue;

    let changed = 0n;
    let nbrs = rows[bestU] & nextUncolored;
    while (nbrs !== 0n) {
      const v = ctzBig(nbrs);
      if ((sat[v] & bit) === 0n) {
        sat[v] |= bit;
        changed |= 1n << BigInt(v);
      }
      nbrs &= nbrs - 1n;
    }

    const nextUsed = c === numUsed ? numUsed + 1 : numUsed;
    if (dsaturBig(rows, deg, k, nextUncolored, nextUsed, sat, budget)) return true;

    let ch = changed;
    while (ch !== 0n) {
      const v = ctzBig(ch);
      sat[v] &= ~bit;
      ch &= ch - 1n;
    }
    if (budget.exceeded) return false;
  }
  return false;
}

function computeChromaticNumber(g, rows, deg, m, omega) {
  const n = g.n;
  if (n === 0) return 0;
  if (m === 0) return 1;
  if (isBipartiteBig(rows, n)) return 2;
  const lower = omega !== null ? Math.max(omega, 3) : 3;
  for (let k = lower; k <= n; k++) {
    const ok = isKColorable(g, rows, deg, m, k);
    if (ok === null) return null;
    if (ok) return k;
  }
  return n;
}

// ---------------------------------------------------------------------------
// Bridges (Tarjan) & Edge coloring (chromatic index χ')
// ---------------------------------------------------------------------------

function isBridgeless(g, rows, m) {
  const n = g.n;
  if (n <= 1) return true;
  if (m < n) return false;

  const disc = new Int32Array(n);
  const low = new Int32Array(n);
  const parent = new Int32Array(n).fill(-1);
  const iter = rows.slice();
  const stack = new Int32Array(n);
  let timer = 1;
  let top = 0;

  disc[0] = timer;
  low[0] = timer;
  timer++;
  stack[top++] = 0;

  while (top > 0) {
    const u = stack[top - 1];
    const mask = iter[u];
    if (mask !== 0n) {
      const v = ctzBig(mask);
      iter[u] = mask & (mask - 1n);
      if (v === parent[u]) continue;
      if (disc[v] === 0) {
        parent[v] = u;
        disc[v] = timer;
        low[v] = timer;
        timer++;
        stack[top++] = v;
      } else if (disc[v] < low[u]) {
        low[u] = disc[v];
      }
    } else {
      top--;
      if (top > 0) {
        const p = parent[u];
        if (low[u] > disc[p]) return false;
        if (low[u] < low[p]) low[p] = low[u];
      }
    }
  }
  return timer - 1 === n;
}

function isKEdgeColorable(g, deg, edges, k) {
  if (edges.length === 0) return true;
  if (k <= 0) return false;
  const n = g.n;
  let maxDeg = 0;
  let maxV = 0;
  for (let u = 0; u < n; u++) {
    if (deg[u] > maxDeg) {
      maxDeg = deg[u];
      maxV = u;
    }
  }
  if (maxDeg > k) return false;

  const budget = makeBudget();
  if (k <= 31) {
    const allColors = (1 << k) - 1;
    const used = new Int32Array(n);
    const eu = [];
    const ev = [];
    let nextC = 0;
    for (let i = 0; i < edges.length; i++) {
      const [u, v] = edges[i];
      if (u === maxV || v === maxV) {
        const bit = 1 << nextC++;
        used[u] |= bit;
        used[v] |= bit;
      } else {
        eu.push(u);
        ev.push(v);
      }
    }
    const un = new Int32Array(eu.length);
    for (let i = 0; i < un.length; i++) un[i] = i;
    const ok = edgeColorBt32(eu, ev, used, un, un.length, allColors, budget);
    return budget.exceeded ? null : ok;
  }

  const allColors = allMaskBig(k);
  const used = new Array(n).fill(0n);
  const eu = [];
  const ev = [];
  let nextC = 0;
  for (let i = 0; i < edges.length; i++) {
    const [u, v] = edges[i];
    if (u === maxV || v === maxV) {
      const bit = 1n << BigInt(nextC++);
      used[u] |= bit;
      used[v] |= bit;
    } else {
      eu.push(u);
      ev.push(v);
    }
  }
  const un = new Int32Array(eu.length);
  for (let i = 0; i < un.length; i++) un[i] = i;
  const ok = edgeColorBtBig(eu, ev, used, un, un.length, allColors, budget);
  return budget.exceeded ? null : ok;
}

function edgeColorBt32(eu, ev, used, un, rem, allColors, budget) {
  if (rem === 0) return true;
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return false;
  }
  let bestPos = 0;
  let bestAvail = 0;
  let bestCount = 999999;
  for (let pos = 0; pos < rem; pos++) {
    const idx = un[pos];
    const avail = allColors & ~(used[eu[idx]] | used[ev[idx]]);
    const cnt = popcount32(avail);
    if (cnt === 0) return false;
    if (cnt < bestCount) {
      bestCount = cnt;
      bestPos = pos;
      bestAvail = avail;
      if (cnt === 1) break;
    }
  }
  const last = rem - 1;
  const tmp = un[bestPos];
  un[bestPos] = un[last];
  un[last] = tmp;

  const u = eu[tmp];
  const v = ev[tmp];
  let mask = bestAvail;
  while (mask !== 0) {
    const c = ctz32(mask);
    const bit = 1 << c;
    used[u] |= bit;
    used[v] |= bit;
    if (edgeColorBt32(eu, ev, used, un, last, allColors, budget)) return true;
    used[u] ^= bit;
    used[v] ^= bit;
    if (budget.exceeded) break;
    mask &= mask - 1;
  }

  un[last] = un[bestPos];
  un[bestPos] = tmp;
  return false;
}

function edgeColorBtBig(eu, ev, used, un, rem, allColors, budget) {
  if (rem === 0) return true;
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return false;
  }
  let bestPos = 0;
  let bestAvail = 0n;
  let bestCount = 999999;
  for (let pos = 0; pos < rem; pos++) {
    const idx = un[pos];
    const avail = allColors & ~(used[eu[idx]] | used[ev[idx]]);
    const cnt = popcountBig(avail);
    if (cnt === 0) return false;
    if (cnt < bestCount) {
      bestCount = cnt;
      bestPos = pos;
      bestAvail = avail;
      if (cnt === 1) break;
    }
  }
  const last = rem - 1;
  const tmp = un[bestPos];
  un[bestPos] = un[last];
  un[last] = tmp;

  const u = eu[tmp];
  const v = ev[tmp];
  let mask = bestAvail;
  while (mask !== 0n) {
    const c = ctzBig(mask);
    const bit = 1n << BigInt(c);
    used[u] |= bit;
    used[v] |= bit;
    if (edgeColorBtBig(eu, ev, used, un, last, allColors, budget)) return true;
    used[u] ^= bit;
    used[v] ^= bit;
    if (budget.exceeded) break;
    mask &= mask - 1n;
  }

  un[last] = un[bestPos];
  un[bestPos] = tmp;
  return false;
}

function computeChromaticIndex(g, rows, deg, edges) {
  const n = g.n;
  let maxDeg = 0;
  for (let u = 0; u < n; u++) if (deg[u] > maxDeg) maxDeg = deg[u];
  if (maxDeg === 0) return 0;
  // Kőnig's line-coloring theorem: bipartite graphs are always Class 1.
  if (isBipartiteBig(rows, n)) return maxDeg;
  const ok = isKEdgeColorable(g, deg, edges, maxDeg);
  if (ok === null) return null;
  return ok ? maxDeg : maxDeg + 1;
}

// ---------------------------------------------------------------------------
// Maximum matching (Kuhn for bipartite, branch-and-bound for general)
// ---------------------------------------------------------------------------

function computeMaxMatchingSize(g, rows, m) {
  const n = g.n;
  if (n <= 1 || m === 0) return 0;

  // Check bipartiteness and collect 2-coloring for polynomial-time Kuhn matching.
  const color = new Uint8Array(n);
  let isBip = true;
  const stack = [];
  for (let s = 0; s < n && isBip; s++) {
    if (color[s] !== 0) continue;
    color[s] = 1;
    stack.push(s);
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
  }

  if (isBip) {
    const matchR = new Int32Array(n).fill(-1);
    let matched = 0;
    const visit = (u, visited) => {
      let mask = rows[u] & ~visited.bits;
      while (mask !== 0n) {
        const v = ctzBig(mask);
        mask &= mask - 1n;
        visited.bits |= 1n << BigInt(v);
        if (matchR[v] === -1 || visit(matchR[v], visited)) {
          matchR[v] = u;
          return true;
        }
      }
      return false;
    };
    for (let u = 0; u < n; u++) {
      if (color[u] === 1) {
        if (visit(u, { bits: 0n })) matched++;
      }
    }
    return matched;
  }

  const budget = makeBudget();
  const maxPossible = n >>> 1;
  if (n <= 32) {
    const r32 = extractRows32(g);
    const rem = n === 32 ? -1 : (1 << n) - 1;
    const state = { best: greedyMatching32(r32, rem) };
    if (state.best === maxPossible) return state.best;
    mmBnb32(r32, rem, 0, state, maxPossible, budget);
    return budget.exceeded ? null : state.best;
  }
  const rem = allMaskBig(n);
  const state = { best: greedyMatchingBig(rows, rem) };
  if (state.best === maxPossible) return state.best;
  mmBnbBig(rows, rem, 0, state, maxPossible, budget);
  return budget.exceeded ? null : state.best;
}

function greedyMatching32(r32, rem) {
  let count = 0;
  while (true) {
    let pickU = -1;
    let pickDeg = 999999;
    let scan = rem;
    while (scan !== 0) {
      const u = ctz32(scan);
      const d = popcount32(r32[u] & rem);
      if (d === 0) rem &= ~(1 << u);
      else if (d < pickDeg) {
        pickDeg = d;
        pickU = u;
        if (d === 1) break;
      }
      scan &= scan - 1;
    }
    if (pickU === -1) break;
    let nbrs = r32[pickU] & rem;
    let pickV = ctz32(nbrs);
    let bestVD = popcount32(r32[pickV] & rem);
    nbrs &= nbrs - 1;
    while (nbrs !== 0) {
      const v = ctz32(nbrs);
      const vd = popcount32(r32[v] & rem);
      if (vd < bestVD) {
        bestVD = vd;
        pickV = v;
      }
      nbrs &= nbrs - 1;
    }
    rem &= ~(1 << pickU);
    rem &= ~(1 << pickV);
    count++;
  }
  return count;
}

function mmBnb32(r32, rem, cur, state, globalMax, budget) {
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return;
  }
  let active = 0;
  let minU = -1;
  let minDeg = 999999;
  while (true) {
    let reduced = false;
    active = 0;
    minU = -1;
    minDeg = 999999;
    let scan = rem;
    while (scan !== 0) {
      const u = ctz32(scan);
      const nbrs = r32[u] & rem;
      const d = popcount32(nbrs);
      if (d === 0) {
        rem &= ~(1 << u);
      } else if (d === 1) {
        const v = ctz32(nbrs);
        rem &= ~(1 << u);
        rem &= ~(1 << v);
        cur++;
        reduced = true;
        break;
      } else {
        active++;
        if (d < minDeg) {
          minDeg = d;
          minU = u;
        }
      }
      scan &= scan - 1;
    }
    if (!reduced) break;
  }
  if (cur > state.best) {
    state.best = cur;
    if (state.best === globalMax) return;
  }
  if (active < 2 || cur + (active >>> 1) <= state.best) return;
  const remNoU = rem & ~(1 << minU);
  let nbrs = r32[minU] & rem;
  while (nbrs !== 0) {
    const v = ctz32(nbrs);
    mmBnb32(r32, remNoU & ~(1 << v), cur + 1, state, globalMax, budget);
    if (state.best === globalMax || budget.exceeded) return;
    nbrs &= nbrs - 1;
  }
  mmBnb32(r32, remNoU, cur, state, globalMax, budget);
}

function greedyMatchingBig(rows, rem) {
  let count = 0;
  while (true) {
    let pickU = -1;
    let pickDeg = 999999;
    let scan = rem;
    while (scan !== 0n) {
      const u = ctzBig(scan);
      const d = popcountBig(rows[u] & rem);
      if (d === 0) rem &= ~(1n << BigInt(u));
      else if (d < pickDeg) {
        pickDeg = d;
        pickU = u;
        if (d === 1) break;
      }
      scan &= scan - 1n;
    }
    if (pickU === -1) break;
    let nbrs = rows[pickU] & rem;
    let pickV = ctzBig(nbrs);
    let bestVD = popcountBig(rows[pickV] & rem);
    nbrs &= nbrs - 1n;
    while (nbrs !== 0n) {
      const v = ctzBig(nbrs);
      const vd = popcountBig(rows[v] & rem);
      if (vd < bestVD) {
        bestVD = vd;
        pickV = v;
      }
      nbrs &= nbrs - 1n;
    }
    rem &= ~(1n << BigInt(pickU));
    rem &= ~(1n << BigInt(pickV));
    count++;
  }
  return count;
}

function mmBnbBig(rows, rem, cur, state, globalMax, budget) {
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return;
  }
  let active = 0;
  let minU = -1;
  let minDeg = 999999;
  while (true) {
    let reduced = false;
    active = 0;
    minU = -1;
    minDeg = 999999;
    let scan = rem;
    while (scan !== 0n) {
      const u = ctzBig(scan);
      const nbrs = rows[u] & rem;
      const d = popcountBig(nbrs);
      if (d === 0) {
        rem &= ~(1n << BigInt(u));
      } else if (d === 1) {
        const v = ctzBig(nbrs);
        rem &= ~(1n << BigInt(u));
        rem &= ~(1n << BigInt(v));
        cur++;
        reduced = true;
        break;
      } else {
        active++;
        if (d < minDeg) {
          minDeg = d;
          minU = u;
        }
      }
      scan &= scan - 1n;
    }
    if (!reduced) break;
  }
  if (cur > state.best) {
    state.best = cur;
    if (state.best === globalMax) return;
  }
  if (active < 2 || cur + (active >>> 1) <= state.best) return;
  const remNoU = rem & ~(1n << BigInt(minU));
  let nbrs = rows[minU] & rem;
  while (nbrs !== 0n) {
    const v = ctzBig(nbrs);
    mmBnbBig(rows, remNoU & ~(1n << BigInt(v)), cur + 1, state, globalMax, budget);
    if (state.best === globalMax || budget.exceeded) return;
    nbrs &= nbrs - 1n;
  }
  mmBnbBig(rows, remNoU, cur, state, globalMax, budget);
}

// ---------------------------------------------------------------------------
// Minimum vertex cover
// ---------------------------------------------------------------------------

function computeMinVertexCover(g, rows, m) {
  const n = g.n;
  if (n <= 1 || m === 0) return 0;
  const budget = makeBudget();
  if (n <= 32) {
    const r32 = extractRows32(g);
    const rem = n === 32 ? -1 : (1 << n) - 1;
    const state = { best: greedyVc32(r32, rem) };
    vcBnb32(r32, rem, 0, state, budget);
    return budget.exceeded ? null : state.best;
  }
  const rem = allMaskBig(n);
  const state = { best: greedyVcBig(rows, rem) };
  vcBnbBig(rows, rem, 0, state, budget);
  return budget.exceeded ? null : state.best;
}

function greedyVc32(r32, rem) {
  let count = 0;
  while (true) {
    let bestU = -1;
    let bestDeg = 0;
    let scan = rem;
    while (scan !== 0) {
      const u = ctz32(scan);
      const d = popcount32(r32[u] & rem);
      if (d === 0) rem &= ~(1 << u);
      else if (d > bestDeg) {
        bestDeg = d;
        bestU = u;
      }
      scan &= scan - 1;
    }
    if (bestU === -1) break;
    rem &= ~(1 << bestU);
    count++;
  }
  return count;
}

function vcBnb32(r32, rem, cur, state, budget) {
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return;
  }
  let maxU = -1;
  let maxDeg = 0;
  let edgeSum = 0;
  while (true) {
    let reduced = false;
    maxU = -1;
    maxDeg = 0;
    edgeSum = 0;
    let scan = rem;
    while (scan !== 0) {
      const u = ctz32(scan);
      const nbrs = r32[u] & rem;
      const d = popcount32(nbrs);
      if (d === 0) {
        rem &= ~(1 << u);
      } else if (d === 1) {
        const v = ctz32(nbrs);
        rem &= ~(1 << u);
        rem &= ~(1 << v);
        cur++;
        if (cur >= state.best) return;
        reduced = true;
        break;
      } else {
        edgeSum += d;
        if (d > maxDeg) {
          maxDeg = d;
          maxU = u;
        }
      }
      scan &= scan - 1;
    }
    if (!reduced) break;
  }
  if (edgeSum === 0) {
    if (cur < state.best) state.best = cur;
    return;
  }
  const remEdges = edgeSum >>> 1;
  const degLb = Math.ceil(remEdges / maxDeg);
  if (cur + degLb >= state.best) return;
  if (cur + greedyMatching32(r32, rem) >= state.best) return;

  const nbrs = r32[maxU] & rem;
  const remNoU = rem & ~(1 << maxU);
  vcBnb32(r32, remNoU, cur + 1, state, budget);
  if (budget.exceeded) return;
  const nd = popcount32(nbrs);
  if (cur + nd < state.best) {
    vcBnb32(r32, remNoU & ~nbrs, cur + nd, state, budget);
  }
}

function greedyVcBig(rows, rem) {
  let count = 0;
  while (true) {
    let bestU = -1;
    let bestDeg = 0;
    let scan = rem;
    while (scan !== 0n) {
      const u = ctzBig(scan);
      const d = popcountBig(rows[u] & rem);
      if (d === 0) rem &= ~(1n << BigInt(u));
      else if (d > bestDeg) {
        bestDeg = d;
        bestU = u;
      }
      scan &= scan - 1n;
    }
    if (bestU === -1) break;
    rem &= ~(1n << BigInt(bestU));
    count++;
  }
  return count;
}

function vcBnbBig(rows, rem, cur, state, budget) {
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return;
  }
  let maxU = -1;
  let maxDeg = 0;
  let edgeSum = 0;
  while (true) {
    let reduced = false;
    maxU = -1;
    maxDeg = 0;
    edgeSum = 0;
    let scan = rem;
    while (scan !== 0n) {
      const u = ctzBig(scan);
      const nbrs = rows[u] & rem;
      const d = popcountBig(nbrs);
      if (d === 0) {
        rem &= ~(1n << BigInt(u));
      } else if (d === 1) {
        const v = ctzBig(nbrs);
        rem &= ~(1n << BigInt(u));
        rem &= ~(1n << BigInt(v));
        cur++;
        if (cur >= state.best) return;
        reduced = true;
        break;
      } else {
        edgeSum += d;
        if (d > maxDeg) {
          maxDeg = d;
          maxU = u;
        }
      }
      scan &= scan - 1n;
    }
    if (!reduced) break;
  }
  if (edgeSum === 0) {
    if (cur < state.best) state.best = cur;
    return;
  }
  const remEdges = edgeSum >>> 1;
  const degLb = Math.ceil(remEdges / maxDeg);
  if (cur + degLb >= state.best) return;
  if (cur + greedyMatchingBig(rows, rem) >= state.best) return;

  const nbrs = rows[maxU] & rem;
  const remNoU = rem & ~(1n << BigInt(maxU));
  vcBnbBig(rows, remNoU, cur + 1, state, budget);
  if (budget.exceeded) return;
  const nd = popcountBig(nbrs);
  if (cur + nd < state.best) {
    vcBnbBig(rows, remNoU & ~nbrs, cur + nd, state, budget);
  }
}

// ---------------------------------------------------------------------------
// Domination number γ(G)
// ---------------------------------------------------------------------------

function computeDominationNumber(g, rows) {
  const n = g.n;
  if (n === 0) return 0;
  const budget = makeBudget();

  if (n <= 32) {
    const r32 = extractRows32(g);
    const closed = new Int32Array(n);
    let undom = n === 32 ? -1 : (1 << n) - 1;
    let avail = undom;
    let forced = 0;
    for (let u = 0; u < n; u++) {
      closed[u] = r32[u] | (1 << u);
      if (r32[u] === 0) {
        undom &= ~(1 << u);
        avail &= ~(1 << u);
        forced++;
      }
    }
    const state = { best: forced + greedyDom32(closed, undom, avail) };
    domBnb32(closed, undom, avail, forced, state, budget);
    return budget.exceeded ? null : state.best;
  }

  const closed = new Array(n);
  let undom = allMaskBig(n);
  let avail = undom;
  let forced = 0;
  for (let u = 0; u < n; u++) {
    closed[u] = rows[u] | (1n << BigInt(u));
    if (rows[u] === 0n) {
      undom &= ~(1n << BigInt(u));
      avail &= ~(1n << BigInt(u));
      forced++;
    }
  }
  const state = { best: forced + greedyDomBig(closed, undom, avail) };
  domBnbBig(closed, undom, avail, forced, state, budget);
  return budget.exceeded ? null : state.best;
}

function greedyDom32(closed, undom, avail) {
  let count = 0;
  while (undom !== 0) {
    let bestV = -1;
    let bestCov = 0;
    let scan = avail;
    while (scan !== 0) {
      const v = ctz32(scan);
      const cov = popcount32(closed[v] & undom);
      if (cov > bestCov) {
        bestCov = cov;
        bestV = v;
      }
      scan &= scan - 1;
    }
    if (bestV === -1) break;
    undom &= ~closed[bestV];
    avail &= ~(1 << bestV);
    count++;
  }
  return count;
}

function domBnb32(closed, undom, avail, cur, state, budget) {
  if (undom === 0) {
    if (cur < state.best) state.best = cur;
    return;
  }
  if (cur + 1 >= state.best) return;
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return;
  }
  let maxCov = 0;
  let useful = 0;
  let scanA = avail;
  while (scanA !== 0) {
    const v = ctz32(scanA);
    const cov = popcount32(closed[v] & undom);
    if (cov > 0) {
      useful |= 1 << v;
      if (cov > maxCov) maxCov = cov;
    }
    scanA &= scanA - 1;
  }
  if (maxCov === 0) return;
  const lb = Math.ceil(popcount32(undom) / maxCov);
  if (cur + lb >= state.best) return;

  let pickU = -1;
  let pickCands = 0;
  let minCnt = 999999;
  let scanU = undom;
  while (scanU !== 0) {
    const u = ctz32(scanU);
    const cands = closed[u] & useful;
    const cnt = popcount32(cands);
    if (cnt === 0) return;
    if (cnt < minCnt) {
      minCnt = cnt;
      pickU = u;
      pickCands = cands;
      if (cnt === 1) break;
    }
    scanU &= scanU - 1;
  }
  if (pickU === -1) return;

  const list = [];
  let cm = pickCands;
  while (cm !== 0) {
    const v = ctz32(cm);
    list.push([popcount32(closed[v] & undom), v]);
    cm &= cm - 1;
  }
  list.sort((a, b) => b[0] - a[0]);

  let nextAvail = useful;
  for (let i = 0; i < list.length; i++) {
    const v = list[i][1];
    nextAvail &= ~(1 << v);
    domBnb32(closed, undom & ~closed[v], nextAvail, cur + 1, state, budget);
    if (budget.exceeded) return;
  }
}

function greedyDomBig(closed, undom, avail) {
  let count = 0;
  while (undom !== 0n) {
    let bestV = -1;
    let bestCov = 0;
    let scan = avail;
    while (scan !== 0n) {
      const v = ctzBig(scan);
      const cov = popcountBig(closed[v] & undom);
      if (cov > bestCov) {
        bestCov = cov;
        bestV = v;
      }
      scan &= scan - 1n;
    }
    if (bestV === -1) break;
    undom &= ~closed[bestV];
    avail &= ~(1n << BigInt(bestV));
    count++;
  }
  return count;
}

function domBnbBig(closed, undom, avail, cur, state, budget) {
  if (undom === 0n) {
    if (cur < state.best) state.best = cur;
    return;
  }
  if (cur + 1 >= state.best) return;
  if (++budget.steps > budget.maxSteps) {
    budget.exceeded = true;
    return;
  }
  let maxCov = 0;
  let useful = 0n;
  let scanA = avail;
  while (scanA !== 0n) {
    const v = ctzBig(scanA);
    const cov = popcountBig(closed[v] & undom);
    if (cov > 0) {
      useful |= 1n << BigInt(v);
      if (cov > maxCov) maxCov = cov;
    }
    scanA &= scanA - 1n;
  }
  if (maxCov === 0) return;
  const lb = Math.ceil(popcountBig(undom) / maxCov);
  if (cur + lb >= state.best) return;

  let pickU = -1;
  let pickCands = 0n;
  let minCnt = 999999;
  let scanU = undom;
  while (scanU !== 0n) {
    const u = ctzBig(scanU);
    const cands = closed[u] & useful;
    const cnt = popcountBig(cands);
    if (cnt === 0) return;
    if (cnt < minCnt) {
      minCnt = cnt;
      pickU = u;
      pickCands = cands;
      if (cnt === 1) break;
    }
    scanU &= scanU - 1n;
  }
  if (pickU === -1) return;

  const list = [];
  let cm = pickCands;
  while (cm !== 0n) {
    const v = ctzBig(cm);
    list.push([popcountBig(closed[v] & undom), v]);
    cm &= cm - 1n;
  }
  list.sort((a, b) => b[0] - a[0]);

  let nextAvail = useful;
  for (let i = 0; i < list.length; i++) {
    const v = list[i][1];
    nextAvail &= ~(1n << BigInt(v));
    domBnbBig(closed, undom & ~closed[v], nextAvail, cur + 1, state, budget);
    if (budget.exceeded) return;
  }
}

// ---------------------------------------------------------------------------
// Feedback vertex set size
// ---------------------------------------------------------------------------

function peelLeavesBig(rows, rem) {
  while (true) {
    let changed = false;
    let scan = rem;
    while (scan !== 0n) {
      const u = ctzBig(scan);
      if (popcountBig(rows[u] & rem) <= 1) {
        rem &= ~(1n << BigInt(u));
        changed = true;
      }
      scan &= scan - 1n;
    }
    if (!changed) break;
  }
  return rem;
}

function greedyFvsBig(rows, rem) {
  let count = 0;
  while (true) {
    rem = peelLeavesBig(rows, rem);
    if (rem === 0n) break;
    let bestU = -1;
    let bestDeg = 0;
    let scan = rem;
    while (scan !== 0n) {
      const u = ctzBig(scan);
      const d = popcountBig(rows[u] & rem);
      if (d > bestDeg) {
        bestDeg = d;
        bestU = u;
      }
      scan &= scan - 1n;
    }
    if (bestU === -1) break;
    rem &= ~(1n << BigInt(bestU));
    count++;
  }
  return count;
}

function findShortCycleBig(rows, rem, dist, parent, queue) {
  let bestLen = 999999;
  let bestMask = 0n;
  let scan = rem;
  while (scan !== 0n) {
    const s = ctzBig(scan);
    scan &= scan - 1n;
    queue.length = 0;
    dist[s] = 0;
    parent[s] = -1;
    queue.push(s);

    let head = 0;
    while (head < queue.length) {
      const u = queue[head++];
      if (dist[u] * 2 >= bestLen) break;
      let nbrs = rows[u] & rem;
      while (nbrs !== 0n) {
        const v = ctzBig(nbrs);
        nbrs &= nbrs - 1n;
        if (dist[v] === -1) {
          dist[v] = dist[u] + 1;
          parent[v] = u;
          queue.push(v);
        } else if (parent[u] !== v) {
          const cycLen = dist[u] + dist[v] + 1;
          if (cycLen < bestLen) {
            let mask = 0n;
            let a = u;
            let b = v;
            while (dist[a] > dist[b]) {
              mask |= 1n << BigInt(a);
              a = parent[a];
            }
            while (dist[b] > dist[a]) {
              mask |= 1n << BigInt(b);
              b = parent[b];
            }
            while (a !== b) {
              mask |= (1n << BigInt(a)) | (1n << BigInt(b));
              a = parent[a];
              b = parent[b];
            }
            mask |= 1n << BigInt(a);
            if (popcountBig(mask) === cycLen) {
              bestLen = cycLen;
              bestMask = mask;
            }
          }
        }
      }
    }
    for (let i = 0; i < queue.length; i++) {
      const w = queue[i];
      dist[w] = -1;
      parent[w] = -1;
    }
    if (bestLen === 3) return bestMask;
  }
  return bestLen === 999999 ? null : bestMask;
}

function computeFvsSize(g, rows, m) {
  const n = g.n;
  if (n <= 2 || m <= 2) return 0;
  const rem = peelLeavesBig(rows, allMaskBig(n));
  if (rem === 0n) return 0;
  const state = { best: greedyFvsBig(rows, rem) };
  const budget = makeBudget();
  const dist = new Int32Array(n).fill(-1);
  const parent = new Int32Array(n).fill(-1);
  const queue = [];

  const bnb = (curRem, fixed, cur) => {
    curRem = peelLeavesBig(rows, curRem);
    if (curRem === 0n) {
      if (cur < state.best) state.best = cur;
      return;
    }
    if (cur + 1 >= state.best) return;
    if (++budget.steps > budget.maxSteps) {
      budget.exceeded = true;
      return;
    }
    fixed &= curRem;

    const nv = popcountBig(curRem);
    const degs = [];
    let edgeSum = 0;
    let scan = curRem;
    while (scan !== 0n) {
      const u = ctzBig(scan);
      const d = popcountBig(rows[u] & curRem);
      edgeSum += d;
      if (((fixed >> BigInt(u)) & 1n) === 0n) degs.push(d);
      scan &= scan - 1n;
    }
    const ne = edgeSum >>> 1;
    if (ne >= nv) {
      const need = ne - nv + 1;
      degs.sort((a, b) => b - a);
      let gained = 0;
      let lb = 0;
      for (let i = 0; i < degs.length && gained < need; i++) {
        gained += Math.max(0, degs[i] - 1);
        lb++;
      }
      if (gained < need || cur + lb >= state.best) return;
    }

    const cyc = findShortCycleBig(rows, curRem, dist, parent, queue);
    if (cyc === null) {
      if (cur < state.best) state.best = cur;
      return;
    }
    const branchable = cyc & ~fixed;
    if (branchable === 0n) return;

    const cands = [];
    let bm = branchable;
    while (bm !== 0n) {
      const u = ctzBig(bm);
      cands.push([popcountBig(rows[u] & curRem), u]);
      bm &= bm - 1n;
    }
    cands.sort((a, b) => b[0] - a[0]);

    let nextFixed = fixed;
    for (let i = 0; i < cands.length; i++) {
      const u = cands[i][1];
      const bit = 1n << BigInt(u);
      bnb(curRem & ~bit, nextFixed, cur + 1);
      if (budget.exceeded) return;
      nextFixed |= bit;
    }
  };

  bnb(rem, 0n, 0);
  return budget.exceeded ? null : state.best;
}

// ---------------------------------------------------------------------------
// Vertex connectivity κ(G) and edge connectivity λ(G)
// ---------------------------------------------------------------------------

function isBiconnectedWithout(rows, n, removed, disc, low) {
  const alive = allMaskBig(n) & ~removed;
  const aliveCount = popcountBig(alive);
  if (aliveCount < 3) return false;
  disc.fill(0);
  low.fill(0);
  const start = ctzBig(alive);
  let timer = 0;
  let visited = 0;

  const dfs = (u, parent) => {
    timer++;
    visited++;
    disc[u] = timer;
    low[u] = timer;
    let children = 0;
    let mask = rows[u] & alive;
    while (mask !== 0n) {
      const v = ctzBig(mask);
      mask &= mask - 1n;
      if (disc[v] === 0) {
        children++;
        if (!dfs(v, u)) return false;
        if (low[v] < low[u]) low[u] = low[v];
        if (parent !== -1 && low[v] >= disc[u]) return false;
      } else if (v !== parent && disc[v] < low[u]) {
        low[u] = disc[v];
      }
    }
    if (parent === -1 && children > 1) return false;
    return true;
  };

  return dfs(start, -1) && visited === aliveCount;
}

function isKVertexConnected(rows, deg, n, k, budget) {
  if (k === 0) return true;
  if (n <= k) return false;
  for (let v = 0; v < n; v++) if (deg[v] < k) return false;
  if (k === 1) return isConnectedBig(rows, n, 0n);
  const disc = new Int32Array(n);
  const low = new Int32Array(n);
  if (k === 2) return isBiconnectedWithout(rows, n, 0n, disc, low);
  if (k === 3) {
    if (!isBiconnectedWithout(rows, n, 0n, disc, low)) return false;
    for (let a = 0; a < n; a++) {
      if (!isBiconnectedWithout(rows, n, 1n << BigInt(a), disc, low)) return false;
    }
    return true;
  }

  const checkNoCut = (start, rem, removed) => {
    if (rem === 0) {
      if (++budget.steps > budget.maxSteps) {
        budget.exceeded = true;
        return true;
      }
      return isConnectedBig(rows, n, removed);
    }
    if (n - start < rem) return true;
    for (let v = start; v <= n - rem; v++) {
      if (!checkNoCut(v + 1, rem - 1, removed | (1n << BigInt(v)))) return false;
      if (budget.exceeded) return true;
    }
    return true;
  };

  for (let r = 0; r < k; r++) {
    const ok = checkNoCut(0, r, 0n);
    if (budget.exceeded) return null;
    if (!ok) return false;
  }
  return true;
}

function computeVertexConnectivity(rows, deg, n) {
  if (n <= 1 || !isConnectedBig(rows, n, 0n)) return 0;
  let minDeg = deg[0];
  for (let u = 1; u < n; u++) if (deg[u] < minDeg) minDeg = deg[u];
  if (minDeg === n - 1) return n - 1;
  const budget = makeBudget();
  let k = 0;
  for (let cand = 1; cand <= minDeg; cand++) {
    const ok = isKVertexConnected(rows, deg, n, cand, budget);
    if (ok === null) return null;
    if (ok) k = cand;
    else break;
  }
  return k;
}

function computeEdgeConnectivity(rows, deg, n) {
  if (n <= 1 || !isConnectedBig(rows, n, 0n)) return 0;
  let best = deg[0];
  for (let u = 1; u < n; u++) if (deg[u] < best) best = deg[u];
  const cap = new Int32Array(n * n);
  const resAdj = new Array(n);
  const parent = new Int32Array(n);
  const queue = new Int32Array(n);

  for (let t = 1; t < n; t++) {
    cap.fill(0);
    for (let u = 0; u < n; u++) {
      let mask = rows[u];
      resAdj[u] = mask;
      const base = u * n;
      while (mask !== 0n) {
        const v = ctzBig(mask);
        cap[base + v] = 1;
        mask &= mask - 1n;
      }
    }
    let flow = 0;
    while (flow < best) {
      let head = 0;
      let tail = 0;
      queue[tail++] = 0;
      parent[0] = 0;
      let visited = 1n;
      let found = false;
      while (head < tail && !found) {
        const u = queue[head++];
        let mask = resAdj[u] & ~visited;
        while (mask !== 0n) {
          const v = ctzBig(mask);
          mask &= mask - 1n;
          parent[v] = u;
          visited |= 1n << BigInt(v);
          if (v === t) {
            found = true;
            break;
          }
          queue[tail++] = v;
        }
      }
      if (!found) break;
      let v = t;
      while (v !== 0) {
        const u = parent[v];
        const uv = u * n + v;
        const vu = v * n + u;
        cap[uv]--;
        if (cap[uv] === 0) resAdj[u] &= ~(1n << BigInt(v));
        if (cap[vu] === 0) resAdj[v] |= 1n << BigInt(u);
        cap[vu]++;
        v = u;
      }
      flow++;
    }
    if (flow < best) {
      best = flow;
      if (best === 1) break;
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Planarity (DMP), outerplanarity, series-parallel, K_{3,3}
// ---------------------------------------------------------------------------

function biconnectedBlocksBig(rows, n) {
  const disc = new Int32Array(n);
  const low = new Int32Array(n);
  const parent = new Int32Array(n).fill(-1);
  let timer = 0;
  const edgeStack = [];
  const blocks = [];

  const dfs = (u) => {
    timer++;
    disc[u] = timer;
    low[u] = timer;
    let mask = rows[u];
    while (mask !== 0n) {
      const v = ctzBig(mask);
      mask &= mask - 1n;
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
  };

  for (let s = 0; s < n; s++) {
    if (disc[s] === 0) dfs(s);
  }
  return blocks;
}

function findInitialCycleBig(adj, n) {
  const state = new Uint8Array(n);
  const stack = [];
  const dfs = (u, p) => {
    state[u] = 1;
    stack.push(u);
    let mask = adj[u];
    while (mask !== 0n) {
      const v = ctzBig(mask);
      mask &= mask - 1n;
      if (v === p) continue;
      if (state[v] === 1) {
        const pos = stack.indexOf(v);
        return stack.slice(pos);
      }
      if (state[v] === 0) {
        const c = dfs(v, u);
        if (c) return c;
      }
    }
    stack.pop();
    state[u] = 2;
    return null;
  };
  return dfs(0, -1) || [];
}

function isBlockPlanarBig(edges, maxVert) {
  const m = edges.length;
  if (m <= 8) return true;
  const map = new Int32Array(maxVert).fill(-1);
  let n = 0;
  for (let i = 0; i < m; i++) {
    const u = edges[i][0];
    const v = edges[i][1];
    if (map[u] === -1) map[u] = n++;
    if (map[v] === -1) map[v] = n++;
  }
  if (n <= 4) return true;
  if (m > 3 * n - 6) return false;

  const adj = new Array(n).fill(0n);
  for (let i = 0; i < m; i++) {
    const ru = map[edges[i][0]];
    const rv = map[edges[i][1]];
    adj[ru] |= 1n << BigInt(rv);
    adj[rv] |= 1n << BigInt(ru);
  }
  if (isBipartiteBig(adj, n) && m > 2 * n - 4) return false;

  const cycle = findInitialCycleBig(adj, n);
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

  const faces = [cycle, cycle.slice().reverse()];
  const faceVerts = [inH, inH];
  const all = allMaskBig(n);
  const parent = new Int32Array(n);
  const queue = [];

  while (embeddedEdges < m) {
    const fragments = [];

    // Single unembedded edges between vertices already in H.
    let hm = inH;
    while (hm !== 0n) {
      const u = ctzBig(hm);
      hm &= hm - 1n;
      let rem = adj[u] & inH & ~edgeInH[u] & (~0n << BigInt(u + 1));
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

    // Connected components of G - V(H).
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
          const nbrs = adj[u];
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
    let bestCount = 999999;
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

    const frag = fragments[bestFrag];
    let path;
    if (frag.singleEdge) {
      path = [frag.singleEdge[0], frag.singleEdge[1]];
    } else {
      const a = ctzBig(frag.contacts);
      const otherContacts = frag.contacts & ~(1n << BigInt(a));
      let seen = 1n << BigInt(a);
      queue.length = 0;
      let startNbrs = adj[a] & frag.compVerts;
      while (startNbrs !== 0n) {
        const x = ctzBig(startNbrs);
        startNbrs &= startNbrs - 1n;
        parent[x] = a;
        seen |= 1n << BigInt(x);
        queue.push(x);
      }
      let head = 0;
      path = null;
      while (head < queue.length) {
        const u = queue[head++];
        const reach = adj[u] & otherContacts;
        if (reach !== 0n) {
          const b = ctzBig(reach);
          path = [b];
          let cur = u;
          while (cur !== a) {
            path.push(cur);
            cur = parent[cur];
          }
          path.push(a);
          path.reverse();
          break;
        }
        let next = adj[u] & frag.compVerts & ~seen;
        while (next !== 0n) {
          const w = ctzBig(next);
          next &= next - 1n;
          parent[w] = u;
          seen |= 1n << BigInt(w);
          queue.push(w);
        }
      }
      if (!path) return false;
    }

    const face = faces[bestFace];
    let posA = face.indexOf(path[0]);
    let posB = face.indexOf(path[path.length - 1]);
    if (posA > posB) {
      const t = posA;
      posA = posB;
      posB = t;
      path.reverse();
    }

    for (let w = 0; w < path.length - 1; w++) {
      const u = path[w];
      const v = path[w + 1];
      inH |= (1n << BigInt(u)) | (1n << BigInt(v));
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

function isPlanarBig(rows, n, m) {
  if (n <= 4) return true;
  if (m > 3 * n - 6) return false;
  const blocks = biconnectedBlocksBig(rows, n);
  for (let i = 0; i < blocks.length; i++) {
    if (!isBlockPlanarBig(blocks[i], n)) return false;
  }
  return true;
}

function isOuterplanar(rows, n, m) {
  if (n <= 3) return true;
  // G is outerplanar iff G + K_1 (apex vertex connected to all) is planar.
  const apexRows = new Array(n + 1);
  const allOrig = allMaskBig(n);
  const apexBit = 1n << BigInt(n);
  for (let u = 0; u < n; u++) apexRows[u] = rows[u] | apexBit;
  apexRows[n] = allOrig;
  return isPlanarBig(apexRows, n + 1, m + n);
}

function isSeriesParallel(rows, n) {
  if (n <= 3) return true;
  const adj = rows.slice();
  let rem = allMaskBig(n);
  const stack = [];
  for (let u = 0; u < n; u++) {
    if (popcountBig(adj[u]) <= 2) stack.push(u);
  }
  while (stack.length > 0) {
    const u = stack.pop();
    const uBit = 1n << BigInt(u);
    if ((rem & uBit) === 0n) continue;
    const nbrs = adj[u];
    const d = popcountBig(nbrs);
    if (d > 2) continue;
    rem &= ~uBit;
    adj[u] = 0n;
    if (d === 1) {
      const v = ctzBig(nbrs);
      adj[v] &= ~uBit;
      if (popcountBig(adj[v]) <= 2) stack.push(v);
    } else if (d === 2) {
      const a = ctzBig(nbrs);
      const b = ctzBig(nbrs & ~(1n << BigInt(a)));
      adj[a] = (adj[a] & ~uBit) | (1n << BigInt(b));
      adj[b] = (adj[b] & ~uBit) | (1n << BigInt(a));
      if (popcountBig(adj[a]) <= 2) stack.push(a);
      if (popcountBig(adj[b]) <= 2) stack.push(b);
    }
  }
  return rem === 0n;
}

function hasK33Subgraph(rows, deg, n) {
  if (n < 6) return false;
  const cand = [];
  for (let u = 0; u < n; u++) if (deg[u] >= 3) cand.push(u);
  if (cand.length < 6) return false;
  for (let i = 0; i < cand.length; i++) {
    const a = cand[i];
    const ra = rows[a];
    for (let j = i + 1; j < cand.length; j++) {
      const b = cand[j];
      const rab = ra & rows[b];
      if (popcountBig(rab) < 3) continue;
      for (let k = j + 1; k < cand.length; k++) {
        const c = cand[k];
        const excl = (1n << BigInt(a)) | (1n << BigInt(b)) | (1n << BigInt(c));
        const common = rab & rows[c] & ~excl;
        if (popcountBig(common) >= 3) return true;
      }
    }
  }
  return false;
}

// ---------------------------------------------------------------------------
// Forbidden induced subgraphs
// ---------------------------------------------------------------------------

function hasInducedDiamond(rows, deg, n) {
  if (n < 4) return false;
  for (let u = 0; u < n; u++) {
    if (deg[u] < 3) continue;
    const ru = rows[u];
    for (let v = u + 1; v < n; v++) {
      if (((ru >> BigInt(v)) & 1n) === 0n) continue;
      const common = ru & rows[v];
      if (popcountBig(common) < 2) continue;
      let m1 = common;
      while (m1 !== 0n) {
        const a = ctzBig(m1);
        let m2 = m1 & (m1 - 1n);
        while (m2 !== 0n) {
          const b = ctzBig(m2);
          if (((rows[a] >> BigInt(b)) & 1n) === 0n) return true;
          m2 &= m2 - 1n;
        }
        m1 &= m1 - 1n;
      }
    }
  }
  return false;
}

function hasInducedPaw(rows, deg, n) {
  if (n < 4) return false;
  for (let c = 0; c < n; c++) {
    if (deg[c] < 3) continue;
    const rc = rows[c];
    let ma = rc;
    while (ma !== 0n) {
      const a = ctzBig(ma);
      let mb = ma & (ma - 1n);
      while (mb !== 0n) {
        const b = ctzBig(mb);
        if (((rows[a] >> BigInt(b)) & 1n) !== 0n) {
          const leaves = rc & ~rows[a] & ~rows[b] & ~((1n << BigInt(a)) | (1n << BigInt(b)));
          if (leaves !== 0n) return true;
        }
        mb &= mb - 1n;
      }
      ma &= ma - 1n;
    }
  }
  return false;
}

function hasInducedP4(rows, n) {
  if (n < 4) return false;
  for (let b = 0; b < n; b++) {
    const rb = rows[b];
    for (let c = b + 1; c < n; c++) {
      if (((rb >> BigInt(c)) & 1n) === 0n) continue;
      const rc = rows[c];
      const onlyB = rb & ~rc & ~(1n << BigInt(c));
      const onlyC = rc & ~rb & ~(1n << BigInt(b));
      if (onlyB === 0n || onlyC === 0n) continue;
      let ma = onlyB;
      while (ma !== 0n) {
        const a = ctzBig(ma);
        if ((onlyC & ~rows[a]) !== 0n) return true;
        ma &= ma - 1n;
      }
    }
  }
  return false;
}

function hasInducedBull(rows, deg, n) {
  if (n < 5) return false;
  for (let a = 0; a < n; a++) {
    if (deg[a] < 3) continue;
    const ra = rows[a];
    for (let b = a + 1; b < n; b++) {
      if (deg[b] < 3 || ((ra >> BigInt(b)) & 1n) === 0n) continue;
      const rb = rows[b];
      let mc = ra & rb;
      while (mc !== 0n) {
        const c = ctzBig(mc);
        const rc = rows[c];
        const tri = (1n << BigInt(a)) | (1n << BigInt(b)) | (1n << BigInt(c));
        const onlyA = ra & ~rb & ~rc & ~tri;
        const onlyB = rb & ~ra & ~rc & ~tri;
        if (onlyA !== 0n && onlyB !== 0n) {
          let mx = onlyA;
          while (mx !== 0n) {
            const x = ctzBig(mx);
            if ((onlyB & ~rows[x]) !== 0n) return true;
            mx &= mx - 1n;
          }
        }
        mc &= mc - 1n;
      }
    }
  }
  return false;
}

function hasInducedGem(rows, deg, n) {
  if (n < 5) return false;
  for (let v = 0; v < n; v++) {
    if (deg[v] < 4) continue;
    const rv = rows[v];
    let mb = rv;
    while (mb !== 0n) {
      const b = ctzBig(mb);
      let mc = mb & (mb - 1n);
      while (mc !== 0n) {
        const c = ctzBig(mc);
        if (((rows[b] >> BigInt(c)) & 1n) !== 0n) {
          const rb = rows[b] & rv;
          const rc = rows[c] & rv;
          const onlyB = rb & ~rc & ~(1n << BigInt(c));
          const onlyC = rc & ~rb & ~(1n << BigInt(b));
          if (onlyB !== 0n && onlyC !== 0n) {
            let ma = onlyB;
            while (ma !== 0n) {
              const a = ctzBig(ma);
              if ((onlyC & ~rows[a]) !== 0n) return true;
              ma &= ma - 1n;
            }
          }
        }
        mc &= mc - 1n;
      }
      mb &= mb - 1n;
    }
  }
  return false;
}

function hasInducedCycle(rows, n, len) {
  if (n < len) return false;
  const all = allMaskBig(n);
  const path = new Int32Array(len);
  const budget = makeBudget();

  const bt = (depth, allowed, forbiddenAdj, used) => {
    const cur = path[depth - 1];
    if (depth === len) {
      return ((rows[cur] >> BigInt(path[0])) & 1n) === 1n;
    }
    if (++budget.steps > budget.maxSteps) {
      budget.exceeded = true;
      return false;
    }
    const prev = path[depth - 2];
    const forb = forbiddenAdj | (rows[prev] & ~(1n << BigInt(cur)));
    let nextMask = rows[cur] & allowed & ~used;
    if (depth + 1 < len) {
      nextMask &= ~forb;
    } else {
      nextMask &= rows[path[0]];
      for (let i = 1; i < depth - 1; i++) {
        nextMask &= ~rows[path[i]];
      }
    }
    while (nextMask !== 0n) {
      const v = ctzBig(nextMask);
      path[depth] = v;
      if (bt(depth + 1, allowed, forb, used | (1n << BigInt(v)))) return true;
      if (budget.exceeded) return false;
      nextMask &= nextMask - 1n;
    }
    return false;
  };

  for (let start = 0; start <= n - len; start++) {
    const allowed = all & (~0n << BigInt(start));
    const startBit = 1n << BigInt(start);
    path[0] = start;
    let nbrs = rows[start] & allowed & ~startBit;
    while (nbrs !== 0n) {
      const v = ctzBig(nbrs);
      path[1] = v;
      if (bt(2, allowed, startBit, startBit | (1n << BigInt(v)))) return true;
      if (budget.exceeded) return null;
      nbrs &= nbrs - 1n;
    }
  }
  return false;
}

/**
 * Whether the graph has an induced cycle of odd length at least 5, or null if the step budget runs
 * out. Grows induced paths from the lowest vertex of the cycle, as `has_odd_hole` in Rust does.
 */
function hasOddHole(rows, n) {
  const budget = makeBudget();
  let startNbrs = 0n;
  let closing = 0n;

  // `length` counts the path's vertices without the start; `blocked` may not appear any more.
  const extend = (last, length, next, blocked) => {
    for (; next !== 0n; next &= next - 1n) {
      if (++budget.steps > budget.maxSteps) {
        budget.exceeded = true;
        return false;
      }
      const v = ctzBig(next);
      const nowBlocked = blocked | rows[last] | (1n << BigInt(v));
      const candidates = rows[v] & ~nowBlocked;
      if (length % 2 === 0 && (candidates & closing) !== 0n) return true;
      if (extend(v, length + 1, candidates & ~startNbrs, nowBlocked)) return true;
      if (budget.exceeded) return false;
    }
    return false;
  };

  for (let start = 0; start < n; start++) {
    startNbrs = rows[start];
    const before = (2n << BigInt(start)) - 1n;
    let firsts = startNbrs & ~before;
    while (firsts !== 0n) {
      const first = ctzBig(firsts);
      firsts &= firsts - 1n;
      closing = firsts;
      const blocked = before | (1n << BigInt(first));
      if (extend(first, 1, rows[first] & ~blocked & ~startNbrs, blocked)) return true;
      if (budget.exceeded) return null;
    }
  }
  return false;
}

// ---------------------------------------------------------------------------
// Lazy context cache & public evaluators
// ---------------------------------------------------------------------------

function ensureCache(g, ctx) {
  const c = ctx && typeof ctx === 'object' ? (ctx._hard || (ctx._hard = {})) : {};
  if (c.g !== g) {
    c.g = g;
    c.rows = getRowsBig(g);
    c.deg = getDegrees(g);
    c.m = getEdgeCount(g);
    c.edges = null;
    c.comp = null;
    c.compRows = null;
    c.compDeg = null;
    c.compM = null;
    c.vals = Object.create(null);
  }
  return c;
}

function getEdges(c) {
  if (!c.edges) c.edges = getEdgeList(c.g);
  return c.edges;
}

function getComp(c) {
  if (!c.comp) {
    c.comp = complementGraph(c.g);
    c.compRows = getRowsBig(c.comp);
    c.compDeg = getDegrees(c.comp);
    c.compM = getEdgeCount(c.comp);
  }
  return c.comp;
}

function memo(c, key, fn) {
  if (Object.prototype.hasOwnProperty.call(c.vals, key)) return c.vals[key];
  const v = fn();
  c.vals[key] = v;
  return v;
}

/**
 * Evaluate a numeric property from `HARD_CATALOG`. Returns `number | null`.
 */
export function evalHardNum(g, name, ctx) {
  const c = ensureCache(g, ctx);
  const n = g.n;

  switch (name) {
    case 'clique_number':
      return memo(c, 'omega', () => computeCliqueNumber(g, c.rows, c.m));
    case 'independence_number':
      return memo(c, 'alpha', () => {
        const comp = getComp(c);
        return computeCliqueNumber(comp, c.compRows, c.compM);
      });
    case 'chromatic_number':
      return memo(c, 'chi', () => {
        const omega = memo(c, 'omega', () => computeCliqueNumber(g, c.rows, c.m));
        return computeChromaticNumber(g, c.rows, c.deg, c.m, omega);
      });
    case 'chromatic_index':
      return memo(c, 'chiIndex', () => computeChromaticIndex(g, c.rows, c.deg, getEdges(c)));
    case 'max_matching_size':
      return memo(c, 'matching', () => computeMaxMatchingSize(g, c.rows, c.m));
    case 'min_vertex_cover_size':
      return memo(c, 'vc', () => computeMinVertexCover(g, c.rows, c.m));
    case 'min_edge_cover_size': {
      if (n === 0) return 0;
      for (let u = 0; u < n; u++) if (c.deg[u] === 0) return null;
      const nu = memo(c, 'matching', () => computeMaxMatchingSize(g, c.rows, c.m));
      return nu === null ? null : n - nu;
    }
    case 'domination_number':
      return memo(c, 'dom', () => computeDominationNumber(g, c.rows));
    case 'feedback_vertex_set_size':
      return memo(c, 'fvs', () => computeFvsSize(g, c.rows, c.m));
    case 'vertex_connectivity':
      return memo(c, 'kappa', () => computeVertexConnectivity(c.rows, c.deg, n));
    case 'edge_connectivity':
      return memo(c, 'lambda', () => computeEdgeConnectivity(c.rows, c.deg, n));
    case 'complement_clique_number':
      return memo(c, 'alpha', () => {
        const comp = getComp(c);
        return computeCliqueNumber(comp, c.compRows, c.compM);
      });
    case 'complement_independence_number':
      return memo(c, 'omega', () => computeCliqueNumber(g, c.rows, c.m));
    case 'complement_chromatic_number':
      return memo(c, 'compChi', () => {
        const comp = getComp(c);
        const compOmega = memo(c, 'alpha', () => computeCliqueNumber(comp, c.compRows, c.compM));
        return computeChromaticNumber(comp, c.compRows, c.compDeg, c.compM, compOmega);
      });
    case 'nordhaus_gaddum_sum': {
      const chi = evalHardNum(g, 'chromatic_number', ctx || { _hard: c });
      const cchi = evalHardNum(g, 'complement_chromatic_number', ctx || { _hard: c });
      return chi === null || cchi === null ? null : chi + cchi;
    }
    case 'nordhaus_gaddum_prod': {
      const chi = evalHardNum(g, 'chromatic_number', ctx || { _hard: c });
      const cchi = evalHardNum(g, 'complement_chromatic_number', ctx || { _hard: c });
      return chi === null || cchi === null ? null : chi * cchi;
    }
    case 'matching_deficiency': {
      const nu = memo(c, 'matching', () => computeMaxMatchingSize(g, c.rows, c.m));
      return nu === null ? null : n - 2 * nu;
    }
    case 'independence_ratio': {
      if (n === 0) return 0;
      const alpha = memo(c, 'alpha', () => {
        const comp = getComp(c);
        return computeCliqueNumber(comp, c.compRows, c.compM);
      });
      return alpha === null ? null : alpha / n;
    }
    default:
      return null;
  }
}

/**
 * Evaluate a boolean property from `HARD_CATALOG`. Returns `boolean | null`.
 */
export function evalHardBool(g, name, ctx) {
  const c = ensureCache(g, ctx);
  const n = g.n;

  switch (name) {
    case 'is_class_1': {
      let maxDeg = 0;
      for (let u = 0; u < n; u++) if (c.deg[u] > maxDeg) maxDeg = c.deg[u];
      const chiP = memo(c, 'chiIndex', () => computeChromaticIndex(g, c.rows, c.deg, getEdges(c)));
      return chiP === null ? null : chiP === maxDeg;
    }
    case 'is_class_2': {
      let maxDeg = 0;
      for (let u = 0; u < n; u++) if (c.deg[u] > maxDeg) maxDeg = c.deg[u];
      if (maxDeg === 0) return false;
      const chiP = memo(c, 'chiIndex', () => computeChromaticIndex(g, c.rows, c.deg, getEdges(c)));
      return chiP === null ? null : chiP === maxDeg + 1;
    }
    case 'is_snark': {
      if (n < 4) return false;
      for (let u = 0; u < n; u++) if (c.deg[u] !== 3) return false;
      if (!isBridgeless(g, c.rows, c.m)) return false;
      const chiP = memo(c, 'chiIndex', () => computeChromaticIndex(g, c.rows, c.deg, getEdges(c)));
      return chiP === null ? null : chiP === 4;
    }
    case 'has_perfect_matching': {
      if (n % 2 !== 0) return false;
      const nu = memo(c, 'matching', () => computeMaxMatchingSize(g, c.rows, c.m));
      return nu === null ? null : nu * 2 === n;
    }
    case 'is_outerplanar':
      return memo(c, 'outerplanar', () => isOuterplanar(c.rows, n, c.m));
    case 'is_series_parallel':
      return memo(c, 'seriesParallel', () => isSeriesParallel(c.rows, n));
    case 'is_k5_subgraph_free': {
      const hasK5 = hasCliqueOfSize(g, c.rows, c.m, 5);
      return hasK5 === null ? null : !hasK5;
    }
    case 'is_k33_subgraph_free':
      return !hasK33Subgraph(c.rows, c.deg, n);
    case 'is_diamond_free':
      return !hasInducedDiamond(c.rows, c.deg, n);
    case 'is_bull_free':
      return !hasInducedBull(c.rows, c.deg, n);
    case 'is_paw_free':
      return !hasInducedPaw(c.rows, c.deg, n);
    case 'is_c5_free': {
      const hasC5 = memo(c, 'hasC5', () => hasInducedCycle(c.rows, n, 5));
      return hasC5 === null ? null : !hasC5;
    }
    case 'is_p4_free':
      return !hasInducedP4(c.rows, n);
    case 'is_gem_free':
      return !hasInducedGem(c.rows, c.deg, n);
    case 'is_co_bipartite': {
      getComp(c);
      return isBipartiteBig(c.compRows, n);
    }
    case 'is_perfect_small': {
      // Strong perfect graph theorem: no odd hole in the graph or its complement.
      getComp(c);
      if (isBipartiteBig(c.rows, n) || isBipartiteBig(c.compRows, n)) return true;
      const hole = hasOddHole(c.rows, n);
      if (hole === true) return false;
      const antihole = hasOddHole(c.compRows, n);
      if (antihole === true) return false;
      return hole === null || antihole === null ? null : true;
    }
    default:
      return null;
  }
}

/**
 * Evaluate all 34 properties in `HARD_CATALOG` and return a plain object
 * mapping each property ID to its exact value (`number | boolean | null`).
 */
export function evalHardAll(g, ctx) {
  const sharedCtx = ctx && typeof ctx === 'object' ? ctx : {};
  ensureCache(g, sharedCtx);
  const out = {};
  for (let i = 0; i < HARD_CATALOG.length; i++) {
    const entry = HARD_CATALOG[i];
    out[entry.id] =
      entry.kind === 'num'
        ? evalHardNum(g, entry.id, sharedCtx)
        : evalHardBool(g, entry.id, sharedCtx);
  }
  return out;
}
