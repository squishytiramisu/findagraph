/**
 * findagraph — Rich, mathematically exact catalog of graph families.
 *
 * Zero-dependency ES module built on top of `./engine.js`.
 * Exports:
 *   - FAMILY_CATEGORIES: ordered list of category names
 *   - GRAPH_FAMILIES:    array of 69 family definitions
 *   - getFamily(id):     lookup a family descriptor by id
 *   - buildFamily(id, params): construct a graph from a family id and params
 *   - canonicalCoords(id, n):  normalized [{x, y}] coordinates in [-1, 1] for iconic graphs
 */

import {
  createGraph,
  addEdge,
  havelHakimi,
  regularCirculant,
  regularBipartite,
  randomRegular,
  createRng,
  hasEdge,
  removeEdge,
  MAX_N,
} from "./engine.js";

export const FAMILY_CATEGORIES = [
  "Classic & Famous",
  "Platonic & Polyhedral",
  "Parametric",
  "Bipartite & Extremal",
  "Symmetric & Kneser",
  "Network & Random",
  "Degree Sequence",
];

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

/** Largest hypercube dimension with 2^d <= MAX_N. */
const MAX_HYPERCUBE_D = Math.floor(Math.log2(MAX_N));

function clampInt(val, fallback, min = 0, max = MAX_N) {
  const n = Number.isFinite(Number(val)) ? Math.trunc(Number(val)) : fallback;
  return Math.max(min, Math.min(max, n));
}

function clampNum(val, fallback, min, max) {
  const x = Number.isFinite(Number(val)) ? Number(val) : fallback;
  return Math.max(min, Math.min(max, x));
}

function parseIntList(input, fallback = []) {
  if (Array.isArray(input)) {
    return input
      .map((x) => Math.trunc(Number(x)))
      .filter((x) => Number.isFinite(x));
  }
  if (typeof input === "string") {
    return input
      .split(/[\s,;]+/)
      .filter(Boolean)
      .map((x) => Math.trunc(Number(x)))
      .filter((x) => Number.isFinite(x));
  }
  return fallback.slice();
}

function addEdges(g, edges) {
  for (let i = 0; i < edges.length; i++) {
    addEdge(g, edges[i][0], edges[i][1]);
  }
  return g;
}

function buildLCF(n, shifts) {
  const g = createGraph(n);
  for (let i = 0; i < n; i++) {
    addEdge(g, i, (i + 1) % n);
  }
  const period = shifts.length;
  for (let i = 0; i < n; i++) {
    const s = shifts[i % period];
    const j = ((i + s) % n + n) % n;
    if (j !== i) addEdge(g, i, j);
  }
  return g;
}

function buildGeneralizedPetersen(n, k) {
  const vn = Math.max(3, Math.min(Math.floor(MAX_N / 2), Math.trunc(n)));
  const vk = ((Math.trunc(k) % vn) + vn) % vn;
  const g = createGraph(2 * vn);
  for (let i = 0; i < vn; i++) {
    addEdge(g, i, (i + 1) % vn);
    addEdge(g, i, vn + i);
    if (vk !== 0 && vk * 2 !== vn) {
      addEdge(g, vn + i, vn + ((i + vk) % vn));
    } else if (vk * 2 === vn && i < vn / 2) {
      addEdge(g, vn + i, vn + ((i + vk) % vn));
    }
  }
  return g;
}

function binom(n, k) {
  if (k < 0 || k > n) return 0;
  if (k === 0 || k === n) return 1;
  const m = Math.min(k, n - k);
  let res = 1;
  for (let i = 1; i <= m; i++) {
    res = Math.round((res * (n - m + i)) / i);
  }
  return res;
}

function generateSubsetsBitmask(n, k) {
  const out = [];
  if (k < 0 || k > n) return out;
  function bt(start, left, mask) {
    if (left === 0) {
      out.push(mask);
      return;
    }
    for (let i = start; i <= n - left; i++) {
      bt(i + 1, left - 1, mask | (1 << i));
    }
  }
  bt(0, k, 0);
  return out;
}

function popcount32(x) {
  x = x - ((x >>> 1) & 0x55555555);
  x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
  return (((x + (x >>> 4)) & 0x0f0f0f0f) * 0x01010101) >>> 24;
}

function isPrime(n) {
  if (n < 2) return false;
  if (n % 2 === 0) return n === 2;
  for (let d = 3; d * d <= n; d += 2) {
    if (n % d === 0) return false;
  }
  return true;
}

function circleRing(count, radius, startAngle = -Math.PI / 2, step = 1) {
  const coords = new Array(count);
  for (let i = 0; i < count; i++) {
    const idx = (i * step) % count;
    const ang = startAngle + (2 * Math.PI * i) / count;
    coords[idx] = { x: radius * Math.cos(ang), y: radius * Math.sin(ang) };
  }
  return coords;
}

function concentricCoords(counts, radii, startAngles = []) {
  const out = [];
  for (let r = 0; r < counts.length; r++) {
    const ring = circleRing(
      counts[r],
      radii[r],
      startAngles[r] !== undefined ? startAngles[r] : -Math.PI / 2
    );
    for (let i = 0; i < ring.length; i++) out.push(ring[i]);
  }
  return out;
}

function normalizeCoords(coords) {
  let maxAbs = 0;
  for (let i = 0; i < coords.length; i++) {
    const ax = Math.abs(coords[i].x);
    const ay = Math.abs(coords[i].y);
    if (ax > maxAbs) maxAbs = ax;
    if (ay > maxAbs) maxAbs = ay;
  }
  if (maxAbs < 1e-12) return coords.map(() => ({ x: 0, y: 0 }));
  const scale = 0.92 / maxAbs;
  return coords.map((p) => ({
    x: Number((p.x * scale).toFixed(5)),
    y: Number((p.y * scale).toFixed(5)),
  }));
}

// ---------------------------------------------------------------------------
// Canonical normalized coordinates for iconic graphs
// ---------------------------------------------------------------------------

/**
 * Return normalized [{ x, y }] coordinates (roughly within [-1, 1]) for
 * iconic graph families, or `null` if no custom canonical embedding exists.
 */
export function canonicalCoords(id, n) {
  switch (id) {
    case "petersen":
      return normalizeCoords(concentricCoords([5, 5], [1.0, 0.48], [-Math.PI / 2, -Math.PI / 2]));

    case "heawood":
      return normalizeCoords(circleRing(14, 1.0, -Math.PI / 2));

    case "mobius_kantor":
      return normalizeCoords(concentricCoords([8, 8], [1.0, 0.56], [-Math.PI / 2, -Math.PI / 2]));

    case "pappus":
      return normalizeCoords(circleRing(18, 1.0, -Math.PI / 2));

    case "desargues":
      return normalizeCoords(concentricCoords([10, 10], [1.0, 0.56], [-Math.PI / 2, -Math.PI / 2]));

    case "wagner":
      return normalizeCoords(circleRing(8, 1.0, -Math.PI / 2 + Math.PI / 8));

    case "herschel":
      return normalizeCoords([
        { x: 0, y: -1.0 }, // 0 top pole
        { x: 0, y: 1.0 },  // 1 bottom pole
        { x: -0.95, y: 0.0 }, // 2 equator
        { x: 0.0, y: 0.0 },   // 3 equator
        { x: 0.95, y: 0.0 },  // 4 equator
        { x: -0.6, y: -0.52 }, // 5 north
        { x: 0.0, y: -0.45 },  // 6 north
        { x: 0.6, y: -0.52 },  // 7 north
        { x: -0.6, y: 0.52 },  // 8 south
        { x: 0.0, y: 0.45 },   // 9 south
        { x: 0.6, y: 0.52 },   // 10 south
      ]);

    case "frucht":
      return normalizeCoords(circleRing(12, 1.0, -Math.PI / 2));

    case "grotzsch": {
      const outer = circleRing(5, 1.0, -Math.PI / 2);
      const inner = circleRing(5, 0.52, -Math.PI / 2);
      return normalizeCoords([...outer, ...inner, { x: 0, y: 0 }]);
    }

    case "chvatal":
      return normalizeCoords([
        { x: -0.95, y: -0.5 },
        { x: -0.35, y: -0.95 },
        { x: 0.35, y: -0.95 },
        { x: 0.95, y: -0.5 },
        { x: 0.95, y: 0.5 },
        { x: 0.45, y: 0.0 },
        { x: 0.0, y: 0.45 },
        { x: -0.45, y: 0.0 },
        { x: -0.95, y: 0.5 },
        { x: 0.0, y: -0.45 },
        { x: 0.35, y: 0.95 },
        { x: -0.35, y: 0.95 },
      ]);

    case "moser_spindle":
      return normalizeCoords([
        { x: 0, y: -0.92 },
        { x: -0.62, y: -0.25 },
        { x: -0.18, y: -0.12 },
        { x: -0.48, y: 0.65 },
        { x: 0.18, y: -0.12 },
        { x: 0.62, y: -0.25 },
        { x: 0.48, y: 0.65 },
      ]);

    case "franklin":
      return normalizeCoords(circleRing(12, 1.0, -Math.PI / 2));

    case "durer":
      return normalizeCoords(concentricCoords([6, 6], [1.0, 0.52], [-Math.PI / 2, -Math.PI / 2]));

    case "tutte_coxeter":
      return normalizeCoords(circleRing(30, 1.0, -Math.PI / 2));

    case "clebsch":
      return normalizeCoords(circleRing(16, 1.0, -Math.PI / 2));

    case "tetrahedron":
      return normalizeCoords([
        { x: 0, y: -0.95 },
        { x: 0.88, y: 0.55 },
        { x: -0.88, y: 0.55 },
        { x: 0, y: 0.05 },
      ]);

    case "cube": {
      // Standard Q_3 bit indexing: 0..7 where u ^ (1<<bit) are neighbors
      return normalizeCoords([
        { x: -0.85, y: -0.45 }, // 000
        { x: 0.15, y: -0.45 },  // 001
        { x: -0.85, y: 0.55 },  // 010
        { x: 0.15, y: 0.55 },   // 011
        { x: -0.25, y: -0.85 }, // 100
        { x: 0.75, y: -0.85 },  // 101
        { x: -0.25, y: 0.15 },  // 110
        { x: 0.75, y: 0.15 },   // 111
      ]);
    }

    case "octahedron":
      return normalizeCoords([
        { x: 0, y: -0.95 },
        { x: -0.85, y: -0.15 },
        { x: 0.85, y: 0.15 },
        { x: -0.22, y: 0.25 },
        { x: 0.22, y: -0.25 },
        { x: 0, y: 0.95 },
      ]);

    case "dodecahedron":
      return normalizeCoords(concentricCoords([10, 10], [1.0, 0.52], [-Math.PI / 2, -Math.PI / 2]));

    case "icosahedron": {
      const upper = circleRing(5, 0.72, -Math.PI / 2);
      const lower = circleRing(5, 0.42, -Math.PI / 2 + Math.PI / 5);
      return normalizeCoords([
        { x: 0, y: -1.0 },
        ...upper,
        ...lower,
        { x: 0, y: 1.0 },
      ]);
    }

    case "cuboctahedron":
      return normalizeCoords(circleRing(12, 1.0, -Math.PI / 2));

    case "truncated_tetrahedron": {
      const centers = [
        { x: 0, y: -0.68 },
        { x: 0.65, y: 0.42 },
        { x: -0.65, y: 0.42 },
        { x: 0, y: 0.08 },
      ];
      const r = 0.24;
      const pts = [];
      for (let t = 0; t < 4; t++) {
        for (let k = 0; k < 3; k++) {
          const ang = -Math.PI / 2 + (2 * Math.PI * k) / 3 + t * 0.4;
          pts.push({
            x: centers[t].x + r * Math.cos(ang),
            y: centers[t].y + r * Math.sin(ang),
          });
        }
      }
      return normalizeCoords(pts);
    }

    case "bull":
      return normalizeCoords([
        { x: 0, y: 0.55 },
        { x: -0.45, y: -0.1 },
        { x: 0.45, y: -0.1 },
        { x: -0.82, y: -0.78 },
        { x: 0.82, y: -0.78 },
      ]);

    case "diamond":
      return normalizeCoords([
        { x: -0.85, y: 0 },
        { x: 0, y: -0.65 },
        { x: 0, y: 0.65 },
        { x: 0.85, y: 0 },
      ]);

    case "paw":
      return normalizeCoords([
        { x: -0.85, y: 0 },
        { x: -0.05, y: 0 },
        { x: 0.72, y: -0.58 },
        { x: 0.72, y: 0.58 },
      ]);

    case "butterfly":
      return normalizeCoords([
        { x: 0, y: 0 },
        { x: -0.85, y: -0.58 },
        { x: -0.85, y: 0.58 },
        { x: 0.85, y: -0.58 },
        { x: 0.85, y: 0.58 },
      ]);

    case "claw":
      return normalizeCoords([
        { x: 0, y: 0 },
        { x: 0, y: -0.85 },
        { x: -0.74, y: 0.43 },
        { x: 0.74, y: 0.43 },
      ]);

    case "house":
      return normalizeCoords([
        { x: -0.58, y: 0.75 },
        { x: 0.58, y: 0.75 },
        { x: 0.58, y: -0.15 },
        { x: -0.58, y: -0.15 },
        { x: 0, y: -0.88 },
      ]);

    case "prism": {
      const k = n && n >= 6 && n % 2 === 0 ? n / 2 : 5;
      return normalizeCoords(concentricCoords([k, k], [1.0, 0.52], [-Math.PI / 2, -Math.PI / 2]));
    }

    case "generalized_petersen": {
      const k = n && n >= 6 && n % 2 === 0 ? n / 2 : 5;
      return normalizeCoords(concentricCoords([k, k], [1.0, 0.52], [-Math.PI / 2, -Math.PI / 2]));
    }

    case "circular_ladder": {
      const k = n && n >= 6 && n % 2 === 0 ? n / 2 : 5;
      return normalizeCoords(concentricCoords([k, k], [1.0, 0.52], [-Math.PI / 2, -Math.PI / 2]));
    }

    case "antiprism": {
      const k = n && n >= 6 && n % 2 === 0 ? n / 2 : 4;
      return normalizeCoords(
        concentricCoords([k, k], [1.0, 0.54], [-Math.PI / 2, -Math.PI / 2 + Math.PI / k])
      );
    }

    case "wheel": {
      const rim = n && n >= 4 ? n - 1 : 5;
      return normalizeCoords([...circleRing(rim, 1.0, -Math.PI / 2), { x: 0, y: 0 }]);
    }

    case "friendship": {
      const total = n && n >= 3 ? n : 7;
      const k = Math.floor((total - 1) / 2);
      const pts = [{ x: 0, y: 0 }];
      for (let i = 0; i < k; i++) {
        const base = (2 * Math.PI * i) / k - Math.PI / 2;
        const spread = Math.min(0.45, Math.PI / (k * 2.2));
        pts.push({ x: 0.92 * Math.cos(base - spread), y: 0.92 * Math.sin(base - spread) });
        pts.push({ x: 0.92 * Math.cos(base + spread), y: 0.92 * Math.sin(base + spread) });
      }
      return normalizeCoords(pts);
    }

    case "kneser": {
      if (n === 10) {
        return normalizeCoords(concentricCoords([5, 5], [1.0, 0.48], [-Math.PI / 2, -Math.PI / 2]));
      }
      return n ? normalizeCoords(circleRing(n, 1.0, -Math.PI / 2)) : null;
    }

    default:
      return null;
  }
}

// ---------------------------------------------------------------------------
// Complete catalog of 69 graph families
// ---------------------------------------------------------------------------

export const GRAPH_FAMILIES = [
  // =========================================================================
  // 1. Classic & Famous (28)
  // =========================================================================
  {
    id: "petersen",
    name: "Petersen",
    category: "Classic & Famous",
    desc: "3-regular, girth 5, diameter 2 snark and canonical counterexample (n=10, m=15).",
    params: [],
    build() {
      return buildGeneralizedPetersen(5, 2);
    },
  },
  {
    id: "heawood",
    name: "Heawood",
    category: "Classic & Famous",
    desc: "Smallest (3,6)-cage; bipartite incidence graph of the Fano plane (n=14, m=21).",
    params: [],
    build() {
      const g = createGraph(14);
      for (let i = 0; i < 14; i++) addEdge(g, i, (i + 1) % 14);
      for (let i = 0; i < 14; i += 2) addEdge(g, i, (i + 5) % 14);
      return g;
    },
  },
  {
    id: "mobius_kantor",
    name: "Möbius–Kantor",
    category: "Classic & Famous",
    desc: "Symmetric bipartite cubic graph GP(8,3) of girth 6 (n=16, m=24).",
    params: [],
    build() {
      return buildGeneralizedPetersen(8, 3);
    },
  },
  {
    id: "pappus",
    name: "Pappus",
    category: "Classic & Famous",
    desc: "Distance-regular bipartite Levi graph of the Pappus configuration (n=18, m=27).",
    params: [],
    build() {
      return buildLCF(18, [5, 7, -7, 7, -7, -5]);
    },
  },
  {
    id: "desargues",
    name: "Desargues",
    category: "Classic & Famous",
    desc: "Symmetric bipartite cubic graph GP(10,3), Levi graph of Desargues config (n=20, m=30).",
    params: [],
    build() {
      return buildGeneralizedPetersen(10, 3);
    },
  },
  {
    id: "wagner",
    name: "Wagner",
    category: "Classic & Famous",
    desc: "Möbius ladder M_8; smallest non-planar vertex-transitive cubic graph (n=8, m=12).",
    params: [],
    build() {
      const g = createGraph(8);
      for (let i = 0; i < 8; i++) addEdge(g, i, (i + 1) % 8);
      for (let i = 0; i < 4; i++) addEdge(g, i, i + 4);
      return g;
    },
  },
  {
    id: "herschel",
    name: "Herschel",
    category: "Classic & Famous",
    desc: "Smallest non-Hamiltonian polyhedral graph; bipartite 5+6 (n=11, m=18).",
    params: [],
    build() {
      const g = createGraph(11);
      return addEdges(g, [
        [0, 5], [0, 6], [0, 7],
        [1, 8], [1, 9], [1, 10],
        [2, 5], [2, 6], [2, 8], [2, 9],
        [3, 6], [3, 7], [3, 9], [3, 10],
        [4, 7], [4, 5], [4, 10], [4, 8],
      ]);
    },
  },
  {
    id: "frucht",
    name: "Frucht",
    category: "Classic & Famous",
    desc: "Smallest 3-regular graph with trivial automorphism group (n=12, m=18).",
    params: [],
    build() {
      return buildLCF(12, [-5, -2, -4, 2, 5, -2, 2, 5, -2, -5, 4, 2]);
    },
  },
  {
    id: "grotzsch",
    name: "Grötzsch",
    category: "Classic & Famous",
    desc: "Mycielskian of C_5: smallest triangle-free 4-chromatic graph (n=11, m=20).",
    params: [],
    build() {
      const g = createGraph(11);
      for (let i = 0; i < 5; i++) {
        addEdge(g, i, (i + 1) % 5);
        addEdge(g, 5 + i, (i + 1) % 5);
        addEdge(g, 5 + i, (i + 4) % 5);
        addEdge(g, 10, 5 + i);
      }
      return g;
    },
  },
  {
    id: "chvatal",
    name: "Chvátal",
    category: "Classic & Famous",
    desc: "Smallest triangle-free 4-regular 4-chromatic graph (n=12, m=24).",
    params: [],
    build() {
      const g = createGraph(12);
      return addEdges(g, [
        [0, 1], [0, 4], [0, 6], [0, 9],
        [1, 2], [1, 5], [1, 7],
        [2, 3], [2, 6], [2, 8],
        [3, 4], [3, 7], [3, 9],
        [4, 5], [4, 8],
        [5, 10], [5, 11],
        [6, 10], [6, 11],
        [7, 8], [7, 11],
        [8, 10],
        [9, 10], [9, 11],
      ]);
    },
  },
  {
    id: "moser_spindle",
    name: "Moser Spindle",
    category: "Classic & Famous",
    desc: "Unit-distance graph with chromatic number 4 (n=7, m=11).",
    params: [],
    build() {
      const g = createGraph(7);
      return addEdges(g, [
        [0, 1], [0, 2], [1, 2], [1, 3], [2, 3],
        [0, 4], [0, 5], [4, 5], [4, 6], [5, 6],
        [3, 6],
      ]);
    },
  },
  {
    id: "franklin",
    name: "Franklin",
    category: "Classic & Famous",
    desc: "3-regular bipartite graph embeddable on the Klein bottle (n=12, m=18).",
    params: [],
    build() {
      return buildLCF(12, [5, -5]);
    },
  },
  {
    id: "clebsch",
    name: "Clebsch",
    category: "Classic & Famous",
    desc: "Strongly regular srg(16,5,0,2) triangle-free 5-regular graph (n=16, m=40).",
    params: [],
    build() {
      const g = createGraph(16);
      const jumps = [1, 2, 4, 8, 15];
      for (let u = 0; u < 16; u++) {
        for (const d of jumps) {
          const v = u ^ d;
          if (v > u) addEdge(g, u, v);
        }
      }
      return g;
    },
  },
  {
    id: "tutte_coxeter",
    name: "Tutte–Coxeter",
    category: "Classic & Famous",
    desc: "Unique (3,8)-cage; bipartite cubic graph of girth 8 (n=30, m=45).",
    params: [],
    build() {
      return buildLCF(30, [-13, -9, 7, -7, 9, 13]);
    },
  },
  {
    id: "durer",
    name: "Dürer",
    category: "Classic & Famous",
    desc: "Skeleton of Dürer's solid; generalized Petersen graph GP(6,2) (n=12, m=18).",
    params: [],
    build() {
      return buildGeneralizedPetersen(6, 2);
    },
  },
  {
    id: "bull",
    name: "Bull",
    category: "Classic & Famous",
    desc: "Triangle with two disjoint pendant edges; self-complementary (n=5, m=5).",
    params: [],
    build() {
      return addEdges(createGraph(5), [[0, 1], [1, 2], [2, 0], [1, 3], [2, 4]]);
    },
  },
  {
    id: "diamond",
    name: "Diamond",
    category: "Classic & Famous",
    desc: "Complete graph K_4 minus one edge (n=4, m=5).",
    params: [],
    build() {
      return addEdges(createGraph(4), [[0, 1], [0, 2], [1, 2], [1, 3], [2, 3]]);
    },
  },
  {
    id: "paw",
    name: "Paw",
    category: "Classic & Famous",
    desc: "Triangle with a single pendant edge (n=4, m=4).",
    params: [],
    build() {
      return addEdges(createGraph(4), [[0, 1], [1, 2], [1, 3], [2, 3]]);
    },
  },
  {
    id: "butterfly",
    name: "Butterfly",
    category: "Classic & Famous",
    desc: "Two triangles sharing a single vertex (bowtie / F_2) (n=5, m=6).",
    params: [],
    build() {
      return addEdges(createGraph(5), [[0, 1], [0, 2], [1, 2], [0, 3], [0, 4], [3, 4]]);
    },
  },
  {
    id: "claw",
    name: "Claw",
    category: "Classic & Famous",
    desc: "Star graph K_{1,3}; forbidden subgraph of line graphs (n=4, m=3).",
    params: [],
    build() {
      return addEdges(createGraph(4), [[0, 1], [0, 2], [0, 3]]);
    },
  },
  {
    id: "house",
    name: "House",
    category: "Classic & Famous",
    desc: "Square topped by a triangle; complement of P_5 (n=5, m=6).",
    params: [],
    build() {
      return addEdges(createGraph(5), [[0, 1], [1, 2], [2, 3], [3, 0], [2, 4], [3, 4]]);
    },
  },
  {
    id: "gem",
    name: "Gem",
    category: "Classic & Famous",
    desc: "Fan graph F_{1,4}: path P_4 joined to a universal vertex (n=5, m=7).",
    params: [],
    build() {
      return addEdges(createGraph(5), [[0, 1], [1, 2], [2, 3], [4, 0], [4, 1], [4, 2], [4, 3]]);
    },
  },
  {
    id: "dart",
    name: "Dart",
    category: "Classic & Famous",
    desc: "Diamond with one pendant edge attached to a degree-3 vertex (n=5, m=6).",
    params: [],
    build() {
      return addEdges(createGraph(5), [[0, 1], [1, 2], [1, 3], [2, 3], [2, 4], [3, 4]]);
    },
  },
  {
    id: "fork",
    name: "Fork",
    category: "Classic & Famous",
    desc: "5-vertex tree obtained by subdividing one edge of the claw (n=5, m=4).",
    params: [],
    build() {
      return addEdges(createGraph(5), [[0, 1], [1, 2], [2, 3], [2, 4]]);
    },
  },
  {
    id: "banner",
    name: "Banner",
    category: "Classic & Famous",
    desc: "4-cycle with a single pendant edge (n=5, m=5).",
    params: [],
    build() {
      return addEdges(createGraph(5), [[0, 1], [1, 2], [2, 3], [3, 0], [3, 4]]);
    },
  },
  {
    id: "cricket",
    name: "Cricket",
    category: "Classic & Famous",
    desc: "Triangle with two pendant edges attached to the same vertex (n=5, m=5).",
    params: [],
    build() {
      return addEdges(createGraph(5), [[0, 1], [1, 2], [2, 0], [0, 3], [0, 4]]);
    },
  },
  {
    id: "net",
    name: "Net",
    category: "Classic & Famous",
    desc: "Triangle with a pendant edge at each vertex (n=6, m=6).",
    params: [],
    build() {
      return addEdges(createGraph(6), [[0, 1], [1, 2], [2, 0], [0, 3], [1, 4], [2, 5]]);
    },
  },
  {
    id: "prism",
    name: "Prism Yₙ",
    category: "Classic & Famous",
    desc: "Cartesian product C_n □ K_2 (n=3 triangular, n=5 pentagonal).",
    params: [{ key: "n", label: "Cycle size n", type: "number", default: 5, min: 3, max: MAX_N / 2, step: 1 }],
    build(params = {}) {
      const k = clampInt(params.n, 5, 3, MAX_N / 2);
      const g = createGraph(2 * k);
      for (let i = 0; i < k; i++) {
        addEdge(g, i, (i + 1) % k);
        addEdge(g, k + i, k + ((i + 1) % k));
        addEdge(g, i, k + i);
      }
      return g;
    },
  },

  // =========================================================================
  // 2. Platonic & Polyhedral (8)
  // =========================================================================
  {
    id: "tetrahedron",
    name: "Tetrahedron",
    category: "Platonic & Polyhedral",
    desc: "Regular tetrahedron skeleton; complete graph K_4 (n=4, m=6).",
    params: [],
    build() {
      const g = createGraph(4);
      for (let u = 0; u < 4; u++) {
        for (let v = u + 1; v < 4; v++) addEdge(g, u, v);
      }
      return g;
    },
  },
  {
    id: "cube",
    name: "Cube (Q₃)",
    category: "Platonic & Polyhedral",
    desc: "3-dimensional hypercube skeleton (n=8, m=12, 3-regular bipartite).",
    params: [],
    build() {
      const g = createGraph(8);
      for (let u = 0; u < 8; u++) {
        for (let bit = 0; bit < 3; bit++) {
          const v = u ^ (1 << bit);
          if (v > u) addEdge(g, u, v);
        }
      }
      return g;
    },
  },
  {
    id: "octahedron",
    name: "Octahedron",
    category: "Platonic & Polyhedral",
    desc: "Regular octahedron skeleton; complete tripartite K_{2,2,2} (n=6, m=12).",
    params: [],
    build() {
      const g = createGraph(6);
      for (let u = 0; u < 6; u++) {
        for (let v = u + 1; v < 6; v++) {
          if (u + v !== 5) addEdge(g, u, v);
        }
      }
      return g;
    },
  },
  {
    id: "dodecahedron",
    name: "Dodecahedron",
    category: "Platonic & Polyhedral",
    desc: "Regular dodecahedron skeleton; GP(10,2) (n=20, m=30, 3-regular planar).",
    params: [],
    build() {
      return buildGeneralizedPetersen(10, 2);
    },
  },
  {
    id: "icosahedron",
    name: "Icosahedron",
    category: "Platonic & Polyhedral",
    desc: "Regular icosahedron skeleton (n=12, m=30, 5-regular planar).",
    params: [],
    build() {
      const g = createGraph(12);
      for (let i = 0; i < 5; i++) {
        addEdge(g, 0, 1 + i);
        addEdge(g, 1 + i, 1 + ((i + 1) % 5));
        addEdge(g, 6 + i, 6 + ((i + 1) % 5));
        addEdge(g, 1 + i, 6 + i);
        addEdge(g, 1 + i, 6 + ((i + 4) % 5));
        addEdge(g, 11, 6 + i);
      }
      return g;
    },
  },
  {
    id: "cuboctahedron",
    name: "Cuboctahedron",
    category: "Platonic & Polyhedral",
    desc: "Archimedean solid; line graph of the cube Q_3 (n=12, m=24, 4-regular).",
    params: [],
    build() {
      const cubeEdges = [];
      for (let u = 0; u < 8; u++) {
        for (let bit = 0; bit < 3; bit++) {
          const v = u ^ (1 << bit);
          if (v > u) cubeEdges.push([u, v]);
        }
      }
      const g = createGraph(12);
      for (let i = 0; i < 12; i++) {
        const [a, b] = cubeEdges[i];
        for (let j = i + 1; j < 12; j++) {
          const [c, d] = cubeEdges[j];
          if (a === c || a === d || b === c || b === d) addEdge(g, i, j);
        }
      }
      return g;
    },
  },
  {
    id: "truncated_tetrahedron",
    name: "Truncated Tetrahedron",
    category: "Platonic & Polyhedral",
    desc: "Archimedean solid with 4 triangles and 4 hexagons (n=12, m=18, 3-regular).",
    params: [],
    build() {
      const g = createGraph(12);
      for (let t = 0; t < 4; t++) {
        const b = 3 * t;
        addEdge(g, b, b + 1);
        addEdge(g, b + 1, b + 2);
        addEdge(g, b + 2, b);
      }
      return addEdges(g, [
        [0, 3], [1, 6], [2, 9],
        [4, 7], [5, 10], [8, 11],
      ]);
    },
  },
  {
    id: "antiprism",
    name: "Antiprism Aₙ",
    category: "Platonic & Polyhedral",
    desc: "4-regular polyhedral skeleton joining two n-cycles by 2n triangles.",
    params: [{ key: "n", label: "Cycle size n", type: "number", default: 4, min: 3, max: MAX_N / 2, step: 1 }],
    build(params = {}) {
      const k = clampInt(params.n, 4, 3, MAX_N / 2);
      const g = createGraph(2 * k);
      for (let i = 0; i < k; i++) {
        addEdge(g, i, (i + 1) % k);
        addEdge(g, k + i, k + ((i + 1) % k));
        addEdge(g, i, k + i);
        addEdge(g, i, k + ((i + 1) % k));
      }
      return g;
    },
  },

  // =========================================================================
  // 3. Parametric (20)
  // =========================================================================
  {
    id: "complete",
    name: "Complete Kₙ",
    category: "Parametric",
    desc: "Every distinct pair of vertices connected by an edge.",
    params: [{ key: "n", label: "Vertices n", type: "number", default: 6, min: 1, max: MAX_N, step: 1 }],
    build(params = {}) {
      const n = clampInt(params.n, 6, 1, MAX_N);
      const g = createGraph(n);
      for (let u = 0; u < n; u++) {
        for (let v = u + 1; v < n; v++) addEdge(g, u, v);
      }
      return g;
    },
  },
  {
    id: "cycle",
    name: "Cycle Cₙ",
    category: "Parametric",
    desc: "Connected 2-regular ring on n vertices.",
    params: [{ key: "n", label: "Vertices n", type: "number", default: 8, min: 3, max: MAX_N, step: 1 }],
    build(params = {}) {
      const n = clampInt(params.n, 8, 3, MAX_N);
      const g = createGraph(n);
      for (let u = 0; u < n; u++) addEdge(g, u, (u + 1) % n);
      return g;
    },
  },
  {
    id: "path",
    name: "Path Pₙ",
    category: "Parametric",
    desc: "Simple linear chain of n vertices and n-1 edges.",
    params: [{ key: "n", label: "Vertices n", type: "number", default: 6, min: 1, max: MAX_N, step: 1 }],
    build(params = {}) {
      const n = clampInt(params.n, 6, 1, MAX_N);
      const g = createGraph(n);
      for (let u = 0; u < n - 1; u++) addEdge(g, u, u + 1);
      return g;
    },
  },
  {
    id: "star",
    name: "Star Sₙ",
    category: "Parametric",
    desc: "Central hub connected to n-1 leaves (K_{1, n-1}).",
    params: [{ key: "n", label: "Vertices n", type: "number", default: 7, min: 2, max: MAX_N, step: 1 }],
    build(params = {}) {
      const n = clampInt(params.n, 7, 2, MAX_N);
      const g = createGraph(n);
      for (let u = 1; u < n; u++) addEdge(g, 0, u);
      return g;
    },
  },
  {
    id: "double_star",
    name: "Double Star",
    category: "Parametric",
    desc: "Two adjacent hubs with a and b pendant leaves respectively.",
    params: [
      { key: "a", label: "Left leaves a", type: "number", default: 3, min: 1, max: MAX_N - 3, step: 1 },
      { key: "b", label: "Right leaves b", type: "number", default: 3, min: 1, max: MAX_N - 3, step: 1 },
    ],
    build(params = {}) {
      const a = clampInt(params.a, 3, 1, MAX_N - 3);
      const b = clampInt(params.b, 3, 1, Math.max(1, MAX_N - 2 - a));
      const g = createGraph(2 + a + b);
      addEdge(g, 0, 1);
      for (let i = 0; i < a; i++) addEdge(g, 0, 2 + i);
      for (let i = 0; i < b; i++) addEdge(g, 1, 2 + a + i);
      return g;
    },
  },
  {
    id: "wheel",
    name: "Wheel Wₙ",
    category: "Parametric",
    desc: "Central hub joined to every vertex of an (n-1)-cycle rim.",
    params: [{ key: "n", label: "Vertices n", type: "number", default: 6, min: 4, max: MAX_N, step: 1 }],
    build(params = {}) {
      const n = clampInt(params.n, 6, 4, MAX_N);
      const rim = n - 1;
      const g = createGraph(n);
      for (let i = 0; i < rim; i++) {
        addEdge(g, i, (i + 1) % rim);
        addEdge(g, rim, i);
      }
      return g;
    },
  },
  {
    id: "gear",
    name: "Gear Gₙ",
    category: "Parametric",
    desc: "Wheel graph with every rim edge subdivided (2n+1 vertices, bipartite).",
    params: [{ key: "n", label: "Spokes n", type: "number", default: 6, min: 3, max: MAX_N / 2 - 1, step: 1 }],
    build(params = {}) {
      const k = clampInt(params.n, 6, 3, MAX_N / 2 - 1);
      const rim = 2 * k;
      const g = createGraph(rim + 1);
      for (let i = 0; i < rim; i++) {
        addEdge(g, i, (i + 1) % rim);
        if (i % 2 === 0) addEdge(g, rim, i);
      }
      return g;
    },
  },
  {
    id: "helm",
    name: "Helm Hₙ",
    category: "Parametric",
    desc: "Wheel graph with a pendant edge attached to each rim vertex (2n+1 vertices).",
    params: [{ key: "n", label: "Rim size n", type: "number", default: 6, min: 3, max: MAX_N / 2 - 1, step: 1 }],
    build(params = {}) {
      const k = clampInt(params.n, 6, 3, MAX_N / 2 - 1);
      const hub = 2 * k;
      const g = createGraph(2 * k + 1);
      for (let i = 0; i < k; i++) {
        addEdge(g, i, (i + 1) % k);
        addEdge(g, hub, i);
        addEdge(g, i, k + i);
      }
      return g;
    },
  },
  {
    id: "ladder",
    name: "Ladder Lₙ",
    category: "Parametric",
    desc: "Cartesian product P_n □ K_2 (2n vertices, bipartite planar).",
    params: [{ key: "n", label: "Rungs n", type: "number", default: 5, min: 1, max: MAX_N / 2, step: 1 }],
    build(params = {}) {
      const k = clampInt(params.n, 5, 1, MAX_N / 2);
      const g = createGraph(2 * k);
      for (let i = 0; i < k; i++) {
        addEdge(g, i, k + i);
        if (i + 1 < k) {
          addEdge(g, i, i + 1);
          addEdge(g, k + i, k + i + 1);
        }
      }
      return g;
    },
  },
  {
    id: "circular_ladder",
    name: "Circular Ladder CLₙ",
    category: "Parametric",
    desc: "Cartesian product C_n □ K_2 (equivalent to prism Y_n).",
    params: [{ key: "n", label: "Rungs n", type: "number", default: 6, min: 3, max: MAX_N / 2, step: 1 }],
    build(params = {}) {
      const k = clampInt(params.n, 6, 3, MAX_N / 2);
      const g = createGraph(2 * k);
      for (let i = 0; i < k; i++) {
        addEdge(g, i, (i + 1) % k);
        addEdge(g, k + i, k + ((i + 1) % k));
        addEdge(g, i, k + i);
      }
      return g;
    },
  },
  {
    id: "grid",
    name: "Grid a×b",
    category: "Parametric",
    desc: "2D lattice graph P_a □ P_b (bipartite planar).",
    params: [
      { key: "a", label: "Rows a", type: "number", default: 4, min: 1, max: MAX_N, step: 1 },
      { key: "b", label: "Cols b", type: "number", default: 4, min: 1, max: MAX_N, step: 1 },
    ],
    build(params = {}) {
      const a = clampInt(params.a, 4, 1, MAX_N);
      const b = clampInt(params.b, 4, 1, Math.floor(MAX_N / a));
      const g = createGraph(a * b);
      for (let r = 0; r < a; r++) {
        for (let c = 0; c < b; c++) {
          const u = r * b + c;
          if (r + 1 < a) addEdge(g, u, (r + 1) * b + c);
          if (c + 1 < b) addEdge(g, u, r * b + (c + 1));
        }
      }
      return g;
    },
  },
  {
    id: "torus",
    name: "Torus a×b",
    category: "Parametric",
    desc: "Toroidal grid C_a □ C_b (4-regular when a, b ≥ 3).",
    params: [
      { key: "a", label: "Rows a", type: "number", default: 4, min: 3, max: Math.floor(MAX_N / 3), step: 1 },
      { key: "b", label: "Cols b", type: "number", default: 4, min: 3, max: Math.floor(MAX_N / 3), step: 1 },
    ],
    build(params = {}) {
      const a = clampInt(params.a, 4, 3, Math.floor(MAX_N / 3));
      const b = clampInt(params.b, 4, 3, Math.floor(MAX_N / a));
      const g = createGraph(a * b);
      for (let r = 0; r < a; r++) {
        for (let c = 0; c < b; c++) {
          const u = r * b + c;
          addEdge(g, u, ((r + 1) % a) * b + c);
          addEdge(g, u, r * b + ((c + 1) % b));
        }
      }
      return g;
    },
  },
  {
    id: "hypercube",
    name: "Hypercube Q_d",
    category: "Parametric",
    desc: "d-dimensional cube graph (n = 2^d vertices, d-regular bipartite).",
    params: [{ key: "d", label: "Dimension d", type: "number", default: 3, min: 0, max: MAX_HYPERCUBE_D, step: 1 }],
    build(params = {}) {
      const d = clampInt(params.d, 3, 0, MAX_HYPERCUBE_D);
      const n = 1 << d;
      const g = createGraph(n);
      for (let u = 0; u < n; u++) {
        for (let bit = 0; bit < d; bit++) {
          const v = u ^ (1 << bit);
          if (v > u) addEdge(g, u, v);
        }
      }
      return g;
    },
  },
  {
    id: "circulant",
    name: "Circulant Cₙ(S)",
    category: "Parametric",
    desc: "Vertex-transitive graph with edges u ~ (u ± j) mod n for j ∈ S.",
    params: [
      { key: "n", label: "Vertices n", type: "number", default: 10, min: 3, max: MAX_N, step: 1 },
      { key: "jumps", label: "Jumps S", type: "text", default: "1,3" },
    ],
    build(params = {}) {
      const n = clampInt(params.n, 10, 3, MAX_N);
      const jumps = parseIntList(params.jumps, [1, 3]);
      const g = createGraph(n);
      for (let u = 0; u < n; u++) {
        for (const jRaw of jumps) {
          const j = Math.abs(jRaw) % n;
          if (j !== 0) addEdge(g, u, (u + j) % n);
        }
      }
      return g;
    },
  },
  {
    id: "generalized_petersen",
    name: "Generalized Petersen GP(n,k)",
    category: "Parametric",
    desc: "Outer n-cycle joined to inner star polygon {n/k} by spokes.",
    params: [
      { key: "n", label: "Outer n", type: "number", default: 5, min: 3, max: MAX_N / 2, step: 1 },
      { key: "k", label: "Step k", type: "number", default: 2, min: 1, max: MAX_N / 4, step: 1 },
    ],
    build(params = {}) {
      const n = clampInt(params.n, 5, 3, MAX_N / 2);
      const k = clampInt(params.k, 2, 1, Math.max(1, Math.floor((n - 1) / 2)));
      return buildGeneralizedPetersen(n, k);
    },
  },
  {
    id: "book",
    name: "Book Bₚ",
    category: "Parametric",
    desc: "p triangles sharing a single common spine edge (p+2 vertices).",
    params: [{ key: "p", label: "Pages p", type: "number", default: 5, min: 1, max: MAX_N - 2, step: 1 }],
    build(params = {}) {
      const p = clampInt(params.p, 5, 1, MAX_N - 2);
      const g = createGraph(p + 2);
      addEdge(g, 0, 1);
      for (let i = 0; i < p; i++) {
        addEdge(g, 0, 2 + i);
        addEdge(g, 1, 2 + i);
      }
      return g;
    },
  },
  {
    id: "barbell",
    name: "Barbell",
    category: "Parametric",
    desc: "Two disjoint copies of K_k connected by a single bridge edge.",
    params: [{ key: "k", label: "Clique size k", type: "number", default: 4, min: 2, max: MAX_N / 2, step: 1 }],
    build(params = {}) {
      const k = clampInt(params.k, 4, 2, MAX_N / 2);
      const g = createGraph(2 * k);
      for (let u = 0; u < k; u++) {
        for (let v = u + 1; v < k; v++) {
          addEdge(g, u, v);
          addEdge(g, k + u, k + v);
        }
      }
      addEdge(g, k - 1, k);
      return g;
    },
  },
  {
    id: "lollipop",
    name: "Lollipop",
    category: "Parametric",
    desc: "Complete graph K_m connected to a path tail P_p.",
    params: [
      { key: "m", label: "Clique m", type: "number", default: 4, min: 2, max: MAX_N - 1, step: 1 },
      { key: "p", label: "Path tail p", type: "number", default: 3, min: 1, max: MAX_N - 2, step: 1 },
    ],
    build(params = {}) {
      const m = clampInt(params.m, 4, 2, MAX_N - 1);
      const p = clampInt(params.p, 3, 1, MAX_N - m);
      const g = createGraph(m + p);
      for (let u = 0; u < m; u++) {
        for (let v = u + 1; v < m; v++) addEdge(g, u, v);
      }
      addEdge(g, m - 1, m);
      for (let i = 0; i < p - 1; i++) addEdge(g, m + i, m + i + 1);
      return g;
    },
  },
  {
    id: "tadpole",
    name: "Tadpole",
    category: "Parametric",
    desc: "Cycle C_m joined to a path tail P_p at a single vertex.",
    params: [
      { key: "m", label: "Cycle m", type: "number", default: 5, min: 3, max: MAX_N - 1, step: 1 },
      { key: "p", label: "Path tail p", type: "number", default: 3, min: 1, max: MAX_N - 2, step: 1 },
    ],
    build(params = {}) {
      const m = clampInt(params.m, 5, 3, MAX_N - 1);
      const p = clampInt(params.p, 3, 1, MAX_N - m);
      const g = createGraph(m + p);
      for (let i = 0; i < m; i++) addEdge(g, i, (i + 1) % m);
      addEdge(g, 0, m);
      for (let i = 0; i < p - 1; i++) addEdge(g, m + i, m + i + 1);
      return g;
    },
  },
  {
    id: "friendship",
    name: "Friendship (Windmill)",
    category: "Parametric",
    desc: "k triangles joined at a single central vertex (2k+1 vertices).",
    params: [{ key: "k", label: "Triangles k", type: "number", default: 3, min: 1, max: MAX_N / 2 - 1, step: 1 }],
    build(params = {}) {
      const k = clampInt(params.k, 3, 1, MAX_N / 2 - 1);
      const g = createGraph(2 * k + 1);
      for (let i = 0; i < k; i++) {
        const a = 1 + 2 * i;
        const b = a + 1;
        addEdge(g, 0, a);
        addEdge(g, 0, b);
        addEdge(g, a, b);
      }
      return g;
    },
  },

  // =========================================================================
  // 4. Bipartite & Extremal (4)
  // =========================================================================
  {
    id: "complete_bipartite",
    name: "Complete Bipartite K_{a,b}",
    category: "Bipartite & Extremal",
    desc: "All edges between independent sets of sizes a and b.",
    params: [
      { key: "a", label: "Part a", type: "number", default: 3, min: 1, max: MAX_N - 1, step: 1 },
      { key: "b", label: "Part b", type: "number", default: 3, min: 1, max: MAX_N - 1, step: 1 },
    ],
    build(params = {}) {
      const a = clampInt(params.a, 3, 1, MAX_N - 1);
      const b = clampInt(params.b, 3, 1, MAX_N - a);
      const g = createGraph(a + b);
      for (let u = 0; u < a; u++) {
        for (let v = 0; v < b; v++) addEdge(g, u, a + v);
      }
      return g;
    },
  },
  {
    id: "regular_bipartite",
    name: "Regular Bipartite (n,k)",
    category: "Bipartite & Extremal",
    desc: "k-regular bipartite graph on n (even) vertices.",
    params: [
      { key: "n", label: "Vertices n (even)", type: "number", default: 8, min: 2, max: MAX_N, step: 2 },
      { key: "k", label: "Degree k", type: "number", default: 3, min: 0, max: MAX_N / 2, step: 1 },
    ],
    build(params = {}) {
      let n = clampInt(params.n, 8, 2, MAX_N);
      if (n % 2 !== 0) n = n < MAX_N ? n + 1 : n - 1;
      const k = clampInt(params.k, 3, 0, n / 2);
      const g = regularBipartite(n, k);
      if (!g) throw new Error(`Invalid regular bipartite parameters (n=${n}, k=${k})`);
      return g;
    },
  },
  {
    id: "crown",
    name: "Crown Sₙ⁰",
    category: "Bipartite & Extremal",
    desc: "Complete bipartite K_{n,n} minus a perfect matching (2n vertices, (n-1)-regular).",
    params: [{ key: "n", label: "Part size n", type: "number", default: 4, min: 3, max: MAX_N / 2, step: 1 }],
    build(params = {}) {
      const k = clampInt(params.n, 4, 3, MAX_N / 2);
      const g = createGraph(2 * k);
      for (let u = 0; u < k; u++) {
        for (let v = 0; v < k; v++) {
          if (u !== v) addEdge(g, u, k + v);
        }
      }
      return g;
    },
  },
  {
    id: "turan",
    name: "Turán T(n,r)",
    category: "Bipartite & Extremal",
    desc: "Extremal K_{r+1}-free graph: balanced complete r-partite graph on n vertices.",
    params: [
      { key: "n", label: "Vertices n", type: "number", default: 10, min: 2, max: MAX_N, step: 1 },
      { key: "r", label: "Parts r", type: "number", default: 3, min: 1, max: MAX_N, step: 1 },
    ],
    build(params = {}) {
      const n = clampInt(params.n, 10, 2, MAX_N);
      const r = clampInt(params.r, 3, 1, n);
      const g = createGraph(n);
      for (let u = 0; u < n; u++) {
        for (let v = u + 1; v < n; v++) {
          if (u % r !== v % r) addEdge(g, u, v);
        }
      }
      return g;
    },
  },

  // =========================================================================
  // 5. Symmetric & Kneser (3)
  // =========================================================================
  {
    id: "kneser",
    name: "Kneser KG(n,k)",
    category: "Symmetric & Kneser",
    desc: `k-subsets of [n] adjacent when disjoint (KG(5,2)=Petersen; capped at ${MAX_N} vertices).`,
    params: [
      { key: "n", label: "Ground set n", type: "number", default: 5, min: 2, max: 30, step: 1 },
      { key: "k", label: "Subset size k", type: "number", default: 2, min: 1, max: 4, step: 1 },
    ],
    build(params = {}) {
      const n = clampInt(params.n, 5, 2, 30);
      const k = clampInt(params.k, 2, 1, Math.min(n, 4));
      const count = binom(n, k);
      if (count > MAX_N) {
        throw new RangeError(`KG(${n},${k}) has ${count} vertices (exceeds MAX_N=${MAX_N})`);
      }
      const sets = generateSubsetsBitmask(n, k);
      const g = createGraph(sets.length);
      for (let i = 0; i < sets.length; i++) {
        for (let j = i + 1; j < sets.length; j++) {
          if ((sets[i] & sets[j]) === 0) addEdge(g, i, j);
        }
      }
      return g;
    },
  },
  {
    id: "johnson",
    name: "Johnson J(n,k)",
    category: "Symmetric & Kneser",
    desc: `k-subsets of [n] adjacent when |A ∩ B| = k-1 (capped at ${MAX_N} vertices).`,
    params: [
      { key: "n", label: "Ground set n", type: "number", default: 5, min: 2, max: 30, step: 1 },
      { key: "k", label: "Subset size k", type: "number", default: 2, min: 1, max: 4, step: 1 },
    ],
    build(params = {}) {
      const n = clampInt(params.n, 5, 2, 30);
      const k = clampInt(params.k, 2, 1, Math.min(n, 4));
      const count = binom(n, k);
      if (count > MAX_N) {
        throw new RangeError(`J(${n},${k}) has ${count} vertices (exceeds MAX_N=${MAX_N})`);
      }
      const sets = generateSubsetsBitmask(n, k);
      const g = createGraph(sets.length);
      for (let i = 0; i < sets.length; i++) {
        for (let j = i + 1; j < sets.length; j++) {
          if (popcount32(sets[i] & sets[j]) === k - 1) addEdge(g, i, j);
        }
      }
      return g;
    },
  },
  {
    id: "paley",
    name: "Paley P(q)",
    category: "Symmetric & Kneser",
    desc: "Self-complementary strongly regular graph on Z_q (prime q ≡ 1 mod 4).",
    params: [{ key: "q", label: "Prime q ≡ 1 (mod 4)", type: "number", default: 13, min: 5, max: MAX_N, step: 4 }],
    build(params = {}) {
      let q = clampInt(params.q, 13, 5, MAX_N);
      // Snap down to a valid prime if needed; 5 is the smallest.
      while (!isPrime(q) || q % 4 !== 1) q--;
      const isQR = new Uint8Array(q);
      for (let x = 1; x < q; x++) isQR[(x * x) % q] = 1;
      const g = createGraph(q);
      for (let u = 0; u < q; u++) {
        for (let v = u + 1; v < q; v++) {
          if (isQR[(v - u) % q]) addEdge(g, u, v);
        }
      }
      return g;
    },
  },

  // =========================================================================
  // 6. Network & Random (5)
  // =========================================================================
  {
    id: "erdos_renyi",
    name: "Erdős–Rényi G(n,p)",
    category: "Network & Random",
    desc: "Each unordered pair of vertices connected independently with probability p.",
    params: [
      { key: "n", label: "Vertices n", type: "number", default: 12, min: 1, max: MAX_N, step: 1 },
      { key: "p", label: "Edge prob p", type: "number", default: 0.3, min: 0, max: 1, step: 0.05 },
      { key: "seed", label: "Seed", type: "number", default: 2026, min: 1, max: 999999, step: 1 },
    ],
    build(params = {}) {
      const n = clampInt(params.n, 12, 1, MAX_N);
      const p = clampNum(params.p, 0.3, 0, 1);
      const seed = clampInt(params.seed, 2026, 1, 0x7fffffff);
      const rng = createRng(seed);
      const g = createGraph(n);
      for (let u = 0; u < n; u++) {
        for (let v = u + 1; v < n; v++) {
          if (rng.next() < p) addEdge(g, u, v);
        }
      }
      return g;
    },
  },
  {
    id: "random_regular",
    name: "Random Regular Gₙ,d",
    category: "Network & Random",
    desc: "Random d-regular simple graph sampled via degree-preserving 2-switches.",
    params: [
      { key: "n", label: "Vertices n", type: "number", default: 10, min: 4, max: MAX_N, step: 1 },
      { key: "d", label: "Degree d", type: "number", default: 3, min: 0, max: MAX_N - 1, step: 1 },
      { key: "seed", label: "Seed", type: "number", default: 42, min: 1, max: 999999, step: 1 },
    ],
    build(params = {}) {
      const n = clampInt(params.n, 10, 4, MAX_N);
      let d = clampInt(params.d ?? params.k, 3, 0, n - 1);
      if ((n * d) % 2 !== 0) d = d > 0 ? d - 1 : d + 1;
      const seed = clampInt(params.seed, 42, 1, 0x7fffffff);
      const g = randomRegular(n, d, seed);
      if (!g) throw new Error(`Invalid random regular parameters (n=${n}, d=${d})`);
      return g;
    },
  },
  {
    id: "barabasi_albert",
    name: "Barabási–Albert",
    category: "Network & Random",
    desc: "Scale-free network grown by preferential attachment with m edges per new node.",
    params: [
      { key: "n", label: "Vertices n", type: "number", default: 18, min: 3, max: MAX_N, step: 1 },
      { key: "m", label: "Attach m", type: "number", default: 2, min: 1, max: 8, step: 1 },
      { key: "seed", label: "Seed", type: "number", default: 2026, min: 1, max: 999999, step: 1 },
    ],
    build(params = {}) {
      const n = clampInt(params.n, 18, 3, MAX_N);
      const m = clampInt(params.m, 2, 1, Math.min(8, n - 1));
      const seed = clampInt(params.seed, 2026, 1, 0x7fffffff);
      const rng = createRng(seed);
      const g = createGraph(n);
      const m0 = m + 1;
      const stubs = [];
      for (let u = 0; u < m0; u++) {
        for (let v = u + 1; v < m0; v++) {
          addEdge(g, u, v);
          stubs.push(u, v);
        }
      }
      for (let u = m0; u < n; u++) {
        const chosen = new Set();
        let guard = 0;
        while (chosen.size < m && guard < 1000) {
          guard++;
          const target = stubs[rng.int(stubs.length)];
          if (target !== u) chosen.add(target);
        }
        for (const v of chosen) {
          addEdge(g, u, v);
          stubs.push(u, v);
        }
      }
      return g;
    },
  },
  {
    id: "watts_strogatz",
    name: "Watts–Strogatz",
    category: "Network & Random",
    desc: "Small-world graph: ring lattice of degree k with each edge rewired with prob β.",
    params: [
      { key: "n", label: "Vertices n", type: "number", default: 16, min: 4, max: MAX_N, step: 1 },
      { key: "k", label: "Neighbors k (even)", type: "number", default: 4, min: 2, max: 12, step: 2 },
      { key: "beta", label: "Rewire prob β", type: "number", default: 0.25, min: 0, max: 1, step: 0.05 },
      { key: "seed", label: "Seed", type: "number", default: 2026, min: 1, max: 999999, step: 1 },
    ],
    build(params = {}) {
      const n = clampInt(params.n, 16, 4, MAX_N);
      let k = clampInt(params.k, 4, 2, Math.min(12, n - 1));
      if (k % 2 !== 0) k = k > 2 ? k - 1 : 2;
      const half = k / 2;
      const beta = clampNum(params.beta, 0.25, 0, 1);
      const seed = clampInt(params.seed, 2026, 1, 0x7fffffff);
      const rng = createRng(seed);
      const g = createGraph(n);

      const edges = [];
      for (let u = 0; u < n; u++) {
        for (let d = 1; d <= half; d++) {
          const v = (u + d) % n;
          if (addEdge(g, u, v)) edges.push([u, v]);
        }
      }

      // Rewire each forward ring edge with probability beta
      for (let i = 0; i < edges.length; i++) {
        const [u, v] = edges[i];
        if (rng.next() >= beta) continue;
        // Pick a new distinct target not currently adjacent to u
        for (let tries = 0; tries < 64; tries++) {
          const w = rng.int(n);
          if (w === u || w === v) continue;
          if (!hasEdge(g, u, w)) {
            removeEdge(g, u, v);
            addEdge(g, u, w);
            break;
          }
        }
      }
      return g;
    },
  },
  {
    id: "random_tree",
    name: "Random Tree",
    category: "Network & Random",
    desc: "Connected acyclic graph generated by attaching each new vertex to an earlier one.",
    params: [
      { key: "n", label: "Vertices n", type: "number", default: 14, min: 1, max: MAX_N, step: 1 },
      { key: "seed", label: "Seed", type: "number", default: 2026, min: 1, max: 999999, step: 1 },
    ],
    build(params = {}) {
      const n = clampInt(params.n, 14, 1, MAX_N);
      const seed = clampInt(params.seed, 2026, 1, 0x7fffffff);
      const rng = createRng(seed);
      const g = createGraph(n);
      for (let u = 1; u < n; u++) {
        addEdge(g, u, rng.int(u));
      }
      return g;
    },
  },

  // =========================================================================
  // 7. Degree Sequence (1)
  // =========================================================================
  {
    id: "havel_hakimi",
    name: "Havel–Hakimi",
    category: "Degree Sequence",
    desc: "Realizes any graphical degree sequence directly via the Havel–Hakimi algorithm.",
    params: [{ key: "degrees", label: "Degree sequence", type: "text", default: "3,3,3,3,2,2" }],
    build(params = {}) {
      const seq = parseIntList(params.degrees, [3, 3, 3, 3, 2, 2]);
      const g = havelHakimi(seq);
      if (!g) {
        throw new Error(`Degree sequence [${seq.join(", ")}] is not graphical`);
      }
      return g;
    },
  },
];

// Fast id lookup map
const FAMILY_MAP = new Map(GRAPH_FAMILIES.map((f) => [f.id, f]));

/**
 * Look up a graph family descriptor by its unique `id`.
 */
export function getFamily(id) {
  return FAMILY_MAP.get(id) ?? null;
}

/**
 * Build a graph for the given family `id` and optional `params` object.
 * Missing parameters automatically fall back to each param's `default`.
 */
export function buildFamily(id, params = {}) {
  const fam = FAMILY_MAP.get(id);
  if (!fam) {
    throw new Error(`Unknown graph family: "${id}"`);
  }
  const merged = {};
  for (const p of fam.params) {
    merged[p.key] = params[p.key] !== undefined ? params[p.key] : p.default;
  }
  // Preserve any extra alias keys passed directly (e.g. `k` for random_regular)
  for (const k of Object.keys(params)) {
    if (merged[k] === undefined) merged[k] = params[k];
  }
  return fam.build(merged);
}
