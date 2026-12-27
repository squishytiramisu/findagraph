// findagraph — Interactive Publication-Grade Graph Canvas Controller
// Zero dependencies, standard ES module.

const PALETTE = Object.freeze({
  bgExport: '#ffffff',
  ink: '#171715',
  edge: '#2d2c28',
  edgeDimAlpha: 0.16,
  vertexFill: '#ffffff',
  vertexStroke: '#171715',
  accent: '#1d4ed8',
  accentFill: '#eff6ff',
  teal: '#0f766e',
  tealFill: '#f0fdfa',
  bridge: '#b42318',
  mutedText: '#5e5c55',
});

// Restrained print-grade discrete palette for chromatic / degree / core encodings (zero neon).
const DISCRETE_PALETTE = Object.freeze([
  { stroke: '#1d4ed8', fill: '#eff6ff' }, // cobalt
  { stroke: '#0f766e', fill: '#f0fdfa' }, // teal
  { stroke: '#b45309', fill: '#fffbeb' }, // ochre
  { stroke: '#6d28d9', fill: '#f5f3ff' }, // plum
  { stroke: '#b42318', fill: '#fef2f2' }, // rust
  { stroke: '#475569', fill: '#f1f5f9' }, // slate
  { stroke: '#4d7c0f', fill: '#f7fee7' }, // olive
  { stroke: '#57534e', fill: '#f5f5f4' }, // stone
]);

// Restrained sequential tint ramp for degree / core encodings.
const SEQ_RAMP = Object.freeze([
  { stroke: '#64748b', fill: '#f8fafc' },
  { stroke: '#475569', fill: '#f1f5f9' },
  { stroke: '#0f766e', fill: '#f0fdfa' },
  { stroke: '#1d4ed8', fill: '#eff6ff' },
  { stroke: '#b45309', fill: '#fffbeb' },
  { stroke: '#b42318', fill: '#fef2f2' },
]);

const MONO_FONT = 'ui-monospace, SFMono-Regular, Menlo, Consolas, monospace';

const LAYOUT_ANIM_MS = 260;
const MIN_ZOOM = 0.2;
const MAX_ZOOM = 6.0;

/** Label size in CSS pixels for a vertex of radius `r`, or 0 when a label would not fit. */
function labelFontSize(n, r, max) {
  if (n <= 100) return r < 6.5 ? 0 : Math.max(8.5, Math.min(max, r * 0.86));
  return r < 8 ? 0 : Math.min(max, (3 * r) / String(n - 1).length);
}
const DRAG_THRESHOLD_PX = 4;

/** Most edges that are drawn; denser graphs show an evenly spaced sample. */
const MAX_DRAWN_EDGES = 60000;

/** Above this many vertices the force layout approximates distant repulsion. */
const EXACT_LAYOUT_MAX_N = 400;

/**
 * Extract vertex count from a graph object.
 */
function getVertexCount(g) {
  if (!g) return 0;
  if (typeof g.n === 'number') return g.n;
  if (typeof g.numVertices === 'number') return g.numVertices;
  if (Array.isArray(g.adj)) return g.adj.length;
  return 0;
}

/** Neighbors of `u` in a web/engine.js graph, whose row `u` starts at `adj[words * u]`. */
function forEachBitNeighbor(g, u, fn) {
  const row = g.words * u;
  for (let w = 0; w < g.words; w++) {
    let bits = g.adj[row + w];
    while (bits !== 0) {
      fn(32 * w + 31 - Math.clz32(bits & -bits));
      bits &= bits - 1;
    }
  }
}

/** Edges of a web/engine.js graph, thinned evenly to at most MAX_DRAWN_EDGES. */
function getBitRowEdges(g, n) {
  let m = 0;
  for (let u = 0; u < n; u++) {
    forEachBitNeighbor(g, u, (v) => {
      if (v > u) m++;
    });
  }
  const step = Math.max(1, m / MAX_DRAWN_EDGES);
  const out = [];
  let index = 0;
  let next = 0;
  for (let u = 0; u < n; u++) {
    forEachBitNeighbor(g, u, (v) => {
      if (v <= u) return;
      if (index++ >= next) {
        out.push([u, v]);
        next += step;
      }
    });
  }
  return out;
}

/**
 * Extract normalized undirected edge list [[u, v], ...] with u < v.
 */
function getEdges(g, n) {
  if (!g || n <= 0) return [];
  if (g.adj instanceof Uint32Array) return getBitRowEdges(g, n);
  const raw = [];
  if (typeof g.edgeList === 'function') {
    const list = g.edgeList();
    if (Array.isArray(list)) {
      for (let i = 0; i < list.length; i++) {
        const e = list[i];
        if (e && e.length >= 2) raw.push([e[0], e[1]]);
      }
    }
  } else if (Array.isArray(g.edges)) {
    for (let i = 0; i < g.edges.length; i++) {
      const e = g.edges[i];
      if (e && e.length >= 2) raw.push([e[0], e[1]]);
    }
  } else if (g.adj && g.adj.length >= n) {
    const first = g.adj[0];
    if (typeof first === 'bigint') {
      for (let u = 0; u < n; u++) {
        const bits = g.adj[u];
        for (let v = u + 1; v < n; v++) {
          if ((bits >> BigInt(v)) & 1n) raw.push([u, v]);
        }
      }
    } else if (first && typeof first.length === 'number') {
      const looksLikeMatrix =
        first.length === n &&
        g.adj.every((row) => row.length === n && row.every((val) => val === 0 || val === 1));
      if (looksLikeMatrix) {
        for (let u = 0; u < n; u++) {
          const row = g.adj[u];
          for (let v = u + 1; v < n; v++) {
            if (row[v]) raw.push([u, v]);
          }
        }
      } else {
        for (let u = 0; u < n; u++) {
          const nbrs = g.adj[u];
          for (let i = 0; i < nbrs.length; i++) {
            const v = nbrs[i];
            if (v > u && v < n) raw.push([u, v]);
          }
        }
      }
    }
  } else if (typeof g.hasEdge === 'function') {
    for (let u = 0; u < n; u++) {
      for (let v = u + 1; v < n; v++) {
        if (g.hasEdge(u, v)) raw.push([u, v]);
      }
    }
  }

  // Deduplicate and normalize u < v
  const seen = new Set();
  const out = [];
  for (let i = 0; i < raw.length; i++) {
    let u = raw[i][0];
    let v = raw[i][1];
    if (u === v || u < 0 || v < 0 || u >= n || v >= n) continue;
    if (u > v) {
      const t = u;
      u = v;
      v = t;
    }
    const key = `${u}:${v}`;
    if (!seen.has(key)) {
      seen.add(key);
      out.push([u, v]);
    }
  }
  return out;
}

function edgeKey(u, v) {
  return u < v ? `${u}:${v}` : `${v}:${u}`;
}

function normalizeBridgeSet(bridges) {
  const set = new Set();
  if (!bridges) return set;
  if (bridges instanceof Set) {
    for (const item of bridges) {
      if (typeof item === 'string') set.add(item);
      else if (Array.isArray(item) && item.length >= 2) set.add(edgeKey(item[0], item[1]));
    }
    return set;
  }
  if (Array.isArray(bridges)) {
    for (let i = 0; i < bridges.length; i++) {
      const e = bridges[i];
      if (typeof e === 'string') set.add(e);
      else if (Array.isArray(e) && e.length >= 2) set.add(edgeKey(e[0], e[1]));
    }
  }
  return set;
}

function buildAdjacency(n, edges) {
  const adj = Array.from({ length: n }, () => []);
  for (let i = 0; i < edges.length; i++) {
    const [u, v] = edges[i];
    adj[u].push(v);
    adj[v].push(u);
  }
  return adj;
}

/**
 * Compute bipartite 2-coloring via BFS. Returns Array<0|1> or null if odd cycle found.
 */
function computeBipartiteColoring(n, adj) {
  const color = new Array(n).fill(-1);
  for (let s = 0; s < n; s++) {
    if (color[s] !== -1) continue;
    color[s] = 0;
    const queue = [s];
    let head = 0;
    while (head < queue.length) {
      const u = queue[head++];
      const nbrs = adj[u];
      for (let i = 0; i < nbrs.length; i++) {
        const v = nbrs[i];
        if (color[v] === -1) {
          color[v] = color[u] ^ 1;
          queue.push(v);
        } else if (color[v] === color[u]) {
          return null;
        }
      }
    }
  }
  return color;
}

/**
 * Compute BFS eccentricities for each vertex (Infinity if graph disconnected from u).
 */
function computeEccentricities(n, adj) {
  const ecc = new Array(n).fill(0);
  const dist = new Int32Array(n);
  const queue = new Int32Array(n);
  for (let s = 0; s < n; s++) {
    dist.fill(-1);
    dist[s] = 0;
    let qh = 0;
    let qt = 0;
    queue[qt++] = s;
    let maxD = 0;
    while (qh < qt) {
      const u = queue[qh++];
      const du = dist[u];
      if (du > maxD) maxD = du;
      const nbrs = adj[u];
      for (let i = 0; i < nbrs.length; i++) {
        const v = nbrs[i];
        if (dist[v] === -1) {
          dist[v] = du + 1;
          queue[qt++] = v;
        }
      }
    }
    ecc[s] = qt === n ? maxD : Infinity;
  }
  return ecc;
}

/**
 * Compute exact k-core number (degeneracy shell index) for every vertex.
 */
function computeCoreNumbers(n, adj) {
  if (n === 0) return [];
  const deg = adj.map((nbrs) => nbrs.length);
  const removed = new Uint8Array(n);
  const core = new Array(n).fill(0);
  for (let step = 0; step < n; step++) {
    let minV = -1;
    let minD = Infinity;
    for (let i = 0; i < n; i++) {
      if (!removed[i] && deg[i] < minD) {
        minD = deg[i];
        minV = i;
      }
    }
    if (minV === -1) break;
    removed[minV] = 1;
    core[minV] = minD;
    const nbrs = adj[minV];
    for (let i = 0; i < nbrs.length; i++) {
      const v = nbrs[i];
      if (!removed[v] && deg[v] > minD) deg[v]--;
    }
  }
  return core;
}

/**
 * Fast DSATUR greedy vertex coloring fallback for nodeColor === 'chromatic'.
 */
function computeGreedyColoring(n, adj) {
  const colors = new Array(n).fill(-1);
  const sat = Array.from({ length: n }, () => new Set());
  for (let step = 0; step < n; step++) {
    let best = -1;
    let bestSat = -1;
    let bestDeg = -1;
    for (let i = 0; i < n; i++) {
      if (colors[i] !== -1) continue;
      const s = sat[i].size;
      const d = adj[i].length;
      if (s > bestSat || (s === bestSat && d > bestDeg)) {
        best = i;
        bestSat = s;
        bestDeg = d;
      }
    }
    if (best === -1) break;
    const used = sat[best];
    let c = 0;
    while (used.has(c)) c++;
    colors[best] = c;
    const nbrs = adj[best];
    for (let i = 0; i < nbrs.length; i++) {
      if (colors[nbrs[i]] === -1) sat[nbrs[i]].add(c);
    }
  }
  return colors;
}

/**
 * Resolve edge stroke widths for the chosen edgeStyle.
 */
function getEdgeWidths(edgeStyle, m) {
  const dense = m > 80;
  if (edgeStyle === 'bold') {
    return { base: dense ? 1.9 : 2.35, incident: 2.9, bridge: 2.7 };
  }
  if (edgeStyle === 'medium') {
    return { base: dense ? 1.35 : 1.7, incident: 2.3, bridge: 2.1 };
  }
  // 'hairline' (default)
  return { base: dense ? 0.9 : 1.15, incident: 1.9, bridge: 1.75 };
}

/**
 * Normalize an array of {x, y} coordinates into centered world coordinates
 * spanning roughly [-radius, +radius] preserving aspect ratio.
 */
function normalizeCoords(pts, targetSpan = 1.0) {
  const n = pts.length;
  if (n === 0) return [];
  if (n === 1) return [{ x: 0, y: 0 }];

  let minX = Infinity;
  let maxX = -Infinity;
  let minY = Infinity;
  let maxY = -Infinity;
  for (let i = 0; i < n; i++) {
    const p = pts[i];
    if (p.x < minX) minX = p.x;
    if (p.x > maxX) maxX = p.x;
    if (p.y < minY) minY = p.y;
    if (p.y > maxY) maxY = p.y;
  }
  const cx = (minX + maxX) / 2;
  const cy = (minY + maxY) / 2;
  const span = Math.max(maxX - minX, maxY - minY, 1e-6);
  const scale = (targetSpan * 2) / span;

  return pts.map((p) => ({
    x: (p.x - cx) * scale,
    y: (p.y - cy) * scale,
  }));
}

/**
 * Circle layout: vertex 0 at 12 o'clock, clockwise.
 */
function layoutCircle(n) {
  if (n === 0) return [];
  if (n === 1) return [{ x: 0, y: 0 }];
  const pts = new Array(n);
  for (let i = 0; i < n; i++) {
    const a = -Math.PI / 2 + (2 * Math.PI * i) / n;
    pts[i] = { x: Math.cos(a), y: Math.sin(a) };
  }
  return pts;
}

/**
 * Bipartite two-column layout using 2-coloring partition.
 * Falls back to circle layout when not bipartite.
 */
function layoutBipartite(n, adj, providedColoring) {
  const color =
    Array.isArray(providedColoring) && providedColoring.length === n
      ? providedColoring
      : computeBipartiteColoring(n, adj);
  if (!color) return layoutCircle(n);

  const left = [];
  const right = [];
  for (let i = 0; i < n; i++) {
    if (color[i] === 0) left.push(i);
    else right.push(i);
  }
  if (left.length === 0 || right.length === 0) return layoutCircle(n);

  const pts = new Array(n);
  const xSpan = 0.85;
  const ySpan = 1.0;

  for (let i = 0; i < left.length; i++) {
    const y = left.length === 1 ? 0 : -ySpan + (2 * ySpan * i) / (left.length - 1);
    pts[left[i]] = { x: -xSpan, y };
  }
  for (let i = 0; i < right.length; i++) {
    const y = right.length === 1 ? 0 : -ySpan + (2 * ySpan * i) / (right.length - 1);
    pts[right[i]] = { x: xSpan, y };
  }
  return normalizeCoords(pts, 1.0);
}

/**
 * Convert external spectral embedding format into normalized {x, y}[].
 * Supports:
 *  - Array<[number, number]>
 *  - Array<{x: number, y: number}>
 *  - { x: number[], y: number[] }
 */
function parseEmbedding(embedding, n) {
  if (!embedding || n <= 0) return null;
  if (Array.isArray(embedding.positions)) {
    return parseEmbedding(embedding.positions, n);
  }
  if (Array.isArray(embedding) && embedding.length === n) {
    const pts = new Array(n);
    for (let i = 0; i < n; i++) {
      const p = embedding[i];
      if (Array.isArray(p) && p.length >= 2) {
        if (!Number.isFinite(p[0]) || !Number.isFinite(p[1])) return null;
        pts[i] = { x: p[0], y: p[1] };
      } else if (p && typeof p.x === 'number' && typeof p.y === 'number') {
        if (!Number.isFinite(p.x) || !Number.isFinite(p.y)) return null;
        pts[i] = { x: p.x, y: p.y };
      } else {
        return null;
      }
    }
    return normalizeCoords(pts, 1.0);
  }
  if (
    Array.isArray(embedding.x) &&
    Array.isArray(embedding.y) &&
    embedding.x.length === n &&
    embedding.y.length === n
  ) {
    const pts = new Array(n);
    for (let i = 0; i < n; i++) {
      if (!Number.isFinite(embedding.x[i]) || !Number.isFinite(embedding.y[i])) return null;
      pts[i] = { x: embedding.x[i], y: embedding.y[i] };
    }
    return normalizeCoords(pts, 1.0);
  }
  return null;
}

/**
 * Fallback spectral 2D embedding via power iteration on (lambda_max * I - L),
 * deflated against the constant eigenvector 1.
 */
function computeFallbackSpectral(n, adj) {
  if (n <= 1) return layoutCircle(n);
  if (n === 2) return [{ x: -0.8, y: 0 }, { x: 0.8, y: 0 }];

  const deg = adj.map((nbrs) => nbrs.length);
  const maxDeg = Math.max(1, ...deg);
  const shift = 2 * maxDeg + 0.5;

  function matVec(v) {
    const out = new Float64Array(n);
    for (let i = 0; i < n; i++) {
      let s = (shift - deg[i]) * v[i];
      const nbrs = adj[i];
      for (let k = 0; k < nbrs.length; k++) s += v[nbrs[k]];
      out[i] = s;
    }
    return out;
  }

  function orthogonalize(v, basis) {
    // Remove mean (constant eigenvector 1)
    let mean = 0;
    for (let i = 0; i < n; i++) mean += v[i];
    mean /= n;
    for (let i = 0; i < n; i++) v[i] -= mean;

    for (let b = 0; b < basis.length; b++) {
      const u = basis[b];
      let dot = 0;
      for (let i = 0; i < n; i++) dot += v[i] * u[i];
      for (let i = 0; i < n; i++) v[i] -= dot * u[i];
    }

    let norm = 0;
    for (let i = 0; i < n; i++) norm += v[i] * v[i];
    norm = Math.sqrt(norm);
    if (norm < 1e-12) return null;
    for (let i = 0; i < n; i++) v[i] /= norm;
    return v;
  }

  function findVec(basis, seed) {
    const v = new Float64Array(n);
    for (let i = 0; i < n; i++) {
      v[i] = Math.sin((i + 1) * seed + 0.37) + 0.5 * Math.cos((i + 2) * (seed * 1.7));
    }
    if (!orthogonalize(v, basis)) return new Float64Array(n);
    for (let iter = 0; iter < 80; iter++) {
      const next = matVec(v);
      if (!orthogonalize(next, basis)) break;
      let diff = 0;
      for (let i = 0; i < n; i++) {
        const d = next[i] - v[i];
        diff += d * d;
        v[i] = next[i];
      }
      if (diff < 1e-10) break;
    }
    return v;
  }

  const v1 = findVec([], 1.2345);
  const v2 = findVec([v1], 2.71828);
  const pts = new Array(n);
  for (let i = 0; i < n; i++) {
    pts[i] = { x: v1[i], y: v2[i] };
  }
  return normalizeCoords(pts, 1.0);
}

/**
 * Force-directed Fruchterman-Reingold layout with deterministic seeding,
 * clean cooling schedule, gentle centering gravity, and normalization.
 */
function layoutForce(n, edges, adj) {
  if (n === 0) return [];
  if (n === 1) return [{ x: 0, y: 0 }];
  if (n === 2) return [{ x: -0.75, y: 0 }, { x: 0.75, y: 0 }];

  if (n > EXACT_LAYOUT_MAX_N) return layoutForceLarge(n, edges, adj);

  // Deterministic initial placement on a slightly perturbed circle
  const x = new Float64Array(n);
  const y = new Float64Array(n);
  for (let i = 0; i < n; i++) {
    const a = -Math.PI / 2 + (2 * Math.PI * i) / n;
    const r = 0.9 + 0.08 * Math.sin(i * 2.399963);
    x[i] = r * Math.cos(a);
    y[i] = r * Math.sin(a);
  }

  const area = 4.0;
  const k = Math.sqrt(area / n) * 0.92;
  const k2 = k * k;
  const dx = new Float64Array(n);
  const dy = new Float64Array(n);

  const iters = n <= 20 ? 220 : n <= 40 ? 180 : 140;
  const initTemp = 0.45;

  for (let iter = 0; iter < iters; iter++) {
    const t = initTemp * Math.pow(1 - iter / iters, 1.35);
    dx.fill(0);
    dy.fill(0);

    // Repulsive forces between all pairs
    for (let i = 0; i < n; i++) {
      for (let j = i + 1; j < n; j++) {
        let vx = x[i] - x[j];
        let vy = y[i] - y[j];
        let dist2 = vx * vx + vy * vy;
        if (dist2 < 1e-6) {
          vx = 0.001 * ((i + 1) * 0.73 - (j + 1) * 0.37);
          vy = 0.001 * ((j + 1) * 0.51 - (i + 1) * 0.19);
          dist2 = vx * vx + vy * vy + 1e-6;
        }
        const dist = Math.sqrt(dist2);
        const f = k2 / dist;
        const fx = (vx / dist) * f;
        const fy = (vy / dist) * f;
        dx[i] += fx;
        dy[i] += fy;
        dx[j] -= fx;
        dy[j] -= fy;
      }
    }

    // Attractive forces along edges
    for (let e = 0; e < edges.length; e++) {
      const [u, v] = edges[e];
      const vx = x[u] - x[v];
      const vy = y[u] - y[v];
      const dist = Math.sqrt(vx * vx + vy * vy) || 1e-4;
      const f = (dist * dist) / k;
      const fx = (vx / dist) * f;
      const fy = (vy / dist) * f;
      dx[u] -= fx;
      dy[u] -= fy;
      dx[v] += fx;
      dy[v] += fy;
    }

    // Gentle centering gravity keeps disconnected components cohesive
    const grav = 0.12;
    for (let i = 0; i < n; i++) {
      dx[i] -= x[i] * grav;
      dy[i] -= y[i] * grav;
    }

    // Apply clamped displacements
    for (let i = 0; i < n; i++) {
      const disp = Math.sqrt(dx[i] * dx[i] + dy[i] * dy[i]);
      if (disp > 1e-9) {
        const step = Math.min(disp, t);
        x[i] += (dx[i] / disp) * step;
        y[i] += (dy[i] / disp) * step;
      }
    }
  }

  // Handle isolated vertices in a clean minor nudge if needed — already bounded by gravity
  const pts = new Array(n);
  for (let i = 0; i < n; i++) pts[i] = { x: x[i], y: y[i] };

  // Rotate principal axis slightly if needed for horizontal balance? Keep clean normalized coords.
  return normalizeCoords(pts, 1.0);
}

/**
 * Repulsion on every point from all others, treating a distant quadtree cell as one point
 * (Barnes-Hut). Adds `k2 / distance` forces to `dx`, `dy`.
 */
function addRepulsion(x, y, k2, dx, dy) {
  const n = x.length;
  let minX = Infinity;
  let minY = Infinity;
  let size = 1e-9;
  for (let i = 0; i < n; i++) {
    minX = Math.min(minX, x[i]);
    minY = Math.min(minY, y[i]);
  }
  for (let i = 0; i < n; i++) size = Math.max(size, x[i] - minX, y[i] - minY);

  const order = Int32Array.from({ length: n }, (_, i) => i);
  // Each cell holds order[start..end), its centre of mass, and its children.
  const build = (start, end, cx, cy, half, depth) => {
    let mx = 0;
    let my = 0;
    for (let i = start; i < end; i++) {
      mx += x[order[i]];
      my += y[order[i]];
    }
    const cell = { start, end, half, mx: mx / (end - start), my: my / (end - start), children: null };
    if (end - start <= 8 || depth >= 20) return cell;
    const quadrants = [[], [], [], []];
    for (let i = start; i < end; i++) {
      const p = order[i];
      quadrants[(x[p] > cx ? 1 : 0) + (y[p] > cy ? 2 : 0)].push(p);
    }
    cell.children = [];
    let at = start;
    quadrants.forEach((points, q) => {
      if (points.length === 0) return;
      order.set(points, at);
      const h = half / 2;
      cell.children.push(
        build(at, at + points.length, cx + (q & 1 ? h : -h), cy + (q & 2 ? h : -h), h, depth + 1)
      );
      at += points.length;
    });
    return cell;
  };
  const root = build(0, n, minX + size / 2, minY + size / 2, size / 2, 0);

  const stack = [];
  for (let i = 0; i < n; i++) {
    let fx = 0;
    let fy = 0;
    stack.push(root);
    while (stack.length > 0) {
      const cell = stack.pop();
      const vx = x[i] - cell.mx;
      const vy = y[i] - cell.my;
      const dist2 = vx * vx + vy * vy;
      if (4 * cell.half * cell.half < 0.8 * dist2) {
        const f = (k2 * (cell.end - cell.start)) / dist2;
        fx += vx * f;
        fy += vy * f;
      } else if (cell.children) {
        for (const child of cell.children) stack.push(child);
      } else {
        for (let a = cell.start; a < cell.end; a++) {
          const j = order[a];
          if (j === i) continue;
          // Coincident points are pushed apart in index order.
          const px = x[i] - x[j] || (i - j) * 1e-6;
          const py = y[i] - y[j] || (j - i) * 1e-6;
          const f = k2 / Math.max(px * px + py * py, 1e-9);
          fx += px * f;
          fy += py * f;
        }
      }
    }
    dx[i] += fx;
    dy[i] += fy;
  }
}

/**
 * Force-directed layout for large graphs: starts from the spectral layout, which already has the
 * overall shape, then spreads the vertices out.
 */
function layoutForceLarge(n, edges, adj) {
  const start = computeFallbackSpectral(n, adj);
  const x = Float64Array.from(start, (p) => p.x);
  const y = Float64Array.from(start, (p) => p.y);
  const dx = new Float64Array(n);
  const dy = new Float64Array(n);
  const k = Math.sqrt(4 / n);
  // Dense graphs would otherwise be pulled into a single point.
  const pull = Math.min(1, (2 * n) / Math.max(1, edges.length));
  const iters = n <= 2000 ? 80 : n <= 6000 ? 40 : 20;

  for (let iter = 0; iter < iters; iter++) {
    const maxStep = 0.12 * (1 - iter / iters);
    dx.fill(0);
    dy.fill(0);
    addRepulsion(x, y, k * k, dx, dy);
    for (const [u, v] of edges) {
      const vx = x[u] - x[v];
      const vy = y[u] - y[v];
      const f = (pull * Math.sqrt(vx * vx + vy * vy)) / k;
      dx[u] -= vx * f;
      dy[u] -= vy * f;
      dx[v] += vx * f;
      dy[v] += vy * f;
    }
    for (let i = 0; i < n; i++) {
      const fx = dx[i] - x[i] * 0.12;
      const fy = dy[i] - y[i] * 0.12;
      const len = Math.sqrt(fx * fx + fy * fy);
      if (len < 1e-9) continue;
      const step = Math.min(len, maxStep) / len;
      x[i] += fx * step;
      y[i] += fy * step;
    }
  }
  return normalizeCoords(Array.from(x, (px, i) => ({ x: px, y: y[i] })), 1.0);
}

/**
 * Determine crisp node radius in CSS pixels for a given vertex count.
 */
function baseNodeRadius(n) {
  if (n <= 12) return 14;
  if (n <= 24) return 12;
  if (n <= 40) return 10;
  if (n <= 64) return 8.5;
  return Math.max(1.2, 8.5 * Math.sqrt(64 / n));
}

/**
 * Determine default edge opacity based on density / edge count.
 */
function baseEdgeAlpha(n, m) {
  if (m <= 24) return 0.88;
  if (m <= 50) return 0.72;
  if (m <= 100) return 0.52;
  if (m <= 2000) return 0.36;
  return Math.max(0.06, 0.36 * Math.sqrt(2000 / m));
}

function escapeXML(str) {
  return String(str)
    .replaceAll('&', '&amp;')
    .replaceAll('<', '&lt;')
    .replaceAll('>', '&gt;')
    .replaceAll('"', '&quot;')
    .replaceAll("'", '&apos;');
}

function easeOutCubic(t) {
  const u = 1 - t;
  return 1 - u * u * u;
}

/**
 * Create an interactive high-DPI publication-grade graph canvas controller.
 *
 * @param {HTMLCanvasElement|HTMLElement} containerOrCanvas
 * @param {object} [callbacks]
 * @param {(v: number|null) => void} [callbacks.onHover]
 * @param {(v: number|null) => void} [callbacks.onSelect]
 * @param {(u: number, v: number) => void} [callbacks.onToggleEdge]
 * @param {(g: object) => any} [callbacks.computeSpectralEmbedding]
 */
export function createGraphCanvas(containerOrCanvas, callbacks = {}) {
  const cb = callbacks || {};

  let canvas;
  let container;
  let ownsCanvas = false;

  if (containerOrCanvas && containerOrCanvas.tagName === 'CANVAS') {
    canvas = containerOrCanvas;
    container = canvas.parentElement || canvas;
  } else if (containerOrCanvas) {
    container = containerOrCanvas;
    canvas = document.createElement('canvas');
    canvas.style.width = '100%';
    canvas.style.height = '100%';
    canvas.style.display = 'block';
    canvas.setAttribute('role', 'img');
    canvas.setAttribute('aria-label', 'Interactive graph canvas');
    container.appendChild(canvas);
    ownsCanvas = true;
  } else {
    throw new Error('createGraphCanvas requires a <canvas> or container element');
  }

  // One finger scrolls the page up and down, unless it starts on a vertex (see `onTouchStart`).
  canvas.style.touchAction = 'pan-y';
  canvas.style.userSelect = 'none';
  canvas.style.webkitUserSelect = 'none';

  const ctx = canvas.getContext('2d');

  // Viewport dimensions in CSS px
  let width = 1;
  let height = 1;
  let dpr = Math.max(1, window.devicePixelRatio || 1);

  // Graph & derived state
  let graph = null;
  let n = 0;
  let edges = [];
  let adj = [];
  let positions = []; // current world coords {x, y}[]

  // View transform: screen = center + (world * baseScale * zoom) + pan
  let zoom = 1;
  let panX = 0;
  let panY = 0;

  // Render/interaction state
  let layout = 'auto';
  let mode = 'view'; // 'view' | 'edit'
  let showLabels = true;
  let showBridges = false;
  let showBipartite = false;
  let showGrid = true;
  let nodeSize = 'uniform'; // 'uniform' | 'degree' | 'eccentricity'
  let nodeColor = 'plain'; // 'plain' | 'bipartite' | 'degree' | 'chromatic' | 'core'
  let edgeStyle = 'hairline'; // 'hairline' | 'medium' | 'bold'
  let bridgeSet = new Set();
  let bipartiteColoring = null;
  let chromaticColors = null;
  let providedDegrees = null;
  let providedEccentricities = null;
  let spectralEmbedding = null;
  let canonicalCoords = null;
  let thinned = false; // only a sample of the edges is in `edges` and `adj`
  let nodeLooks = null; // cached relative radii and styles for the on-screen drawing

  let hovered = null;
  let selected = null;
  let editSource = null;
  let pointerScreen = null;

  // Drag state
  let activePointerId = null;
  let dragKind = null; // 'vertex' | 'pan' | null
  let dragVertex = -1;
  let dragStartX = 0;
  let dragStartY = 0;
  let dragMoved = false;
  let panStartX = 0;
  let panStartY = 0;

  // Animation state
  let animRaf = 0;
  let renderRaf = 0;
  let destroyed = false;

  const reducedMotionQuery =
    typeof window.matchMedia === 'function'
      ? window.matchMedia('(prefers-reduced-motion: reduce)')
      : null;

  function prefersReducedMotion() {
    return !!(reducedMotionQuery && reducedMotionQuery.matches);
  }

  function getBaseScale() {
    const pad = Math.min(width, height) * 0.16;
    const usable = Math.max(80, Math.min(width, height) - pad * 2);
    return usable / 2;
  }

  function worldToScreen(wx, wy) {
    const s = getBaseScale() * zoom;
    return {
      x: width / 2 + panX + wx * s,
      y: height / 2 + panY + wy * s,
    };
  }

  function screenToWorld(sx, sy) {
    const s = getBaseScale() * zoom;
    return {
      x: (sx - width / 2 - panX) / s,
      y: (sy - height / 2 - panY) / s,
    };
  }

  function getEffectiveRadius() {
    const r = baseNodeRadius(n);
    // Vertices of large graphs grow as you zoom in, until their labels fit.
    if (n > 64) return Math.min(12, r * Math.pow(zoom, 0.75));
    return Math.max(6.5, Math.min(18, r * Math.pow(zoom, 0.25)));
  }

  function getMaxZoom() {
    return n <= 64 ? MAX_ZOOM : MAX_ZOOM * Math.sqrt(n / 64);
  }

  function hitTestVertex(sx, sy) {
    const r = getEffectiveRadius() + 5; // generous hit target
    const r2 = r * r;
    for (let i = n - 1; i >= 0; i--) {
      const p = worldToScreen(positions[i].x, positions[i].y);
      const dx = sx - p.x;
      const dy = sy - p.y;
      if (dx * dx + dy * dy <= r2) return i;
    }
    return null;
  }

  function computeLayoutPositions(kind, targetN = n, targetEdges = edges, targetAdj = adj) {
    if (targetN === 0) return [];
    if (kind === 'canonical') {
      let parsed = parseEmbedding(canonicalCoords, targetN);
      if (!parsed && typeof cb.getCanonicalCoords === 'function') {
        try {
          parsed = parseEmbedding(cb.getCanonicalCoords(graph), targetN);
        } catch {
          parsed = null;
        }
      }
      if (parsed) return parsed;
      return layoutForce(targetN, targetEdges, targetAdj);
    }
    if (kind === 'circle') return layoutCircle(targetN);
    if (kind === 'bipartite') {
      if (thinned && !bipartiteColoring) return layoutCircle(targetN);
      return layoutBipartite(targetN, targetAdj, bipartiteColoring);
    }
    if (kind === 'spectral') {
      let parsed = parseEmbedding(spectralEmbedding, targetN);
      if (!parsed && typeof cb.computeSpectralEmbedding === 'function') {
        try {
          parsed = parseEmbedding(cb.computeSpectralEmbedding(graph), targetN);
        } catch {
          parsed = null;
        }
      }
      return parsed || computeFallbackSpectral(targetN, targetAdj);
    }
    return layoutForce(targetN, targetEdges, targetAdj);
  }

  function cancelAnim() {
    if (animRaf) {
      cancelAnimationFrame(animRaf);
      animRaf = 0;
    }
  }

  function animateTo(targetPts, animate = true) {
    cancelAnim();
    if (
      !animate ||
      prefersReducedMotion() ||
      positions.length !== targetPts.length ||
      positions.length === 0
    ) {
      positions = targetPts.map((p) => ({ x: p.x, y: p.y }));
      scheduleRender();
      return;
    }

    const from = positions.map((p) => ({ x: p.x, y: p.y }));
    const start = performance.now();

    function step(now) {
      if (destroyed) return;
      const t = Math.min(1, (now - start) / LAYOUT_ANIM_MS);
      const e = easeOutCubic(t);
      for (let i = 0; i < targetPts.length; i++) {
        positions[i] = {
          x: from[i].x + (targetPts[i].x - from[i].x) * e,
          y: from[i].y + (targetPts[i].y - from[i].y) * e,
        };
      }
      render();
      if (t < 1) {
        animRaf = requestAnimationFrame(step);
      } else {
        animRaf = 0;
      }
    }

    animRaf = requestAnimationFrame(step);
  }

  function scheduleRender() {
    if (destroyed || renderRaf) return;
    renderRaf = requestAnimationFrame(() => {
      renderRaf = 0;
      render();
    });
  }

  function getClosedNeighborhood(v) {
    const set = new Set();
    if (v === null || v === undefined || v < 0 || v >= n) return set;
    set.add(v);
    if (graph.adj instanceof Uint32Array) {
      forEachBitNeighbor(graph, v, (w) => set.add(w));
      return set;
    }
    const nbrs = adj[v];
    for (let i = 0; i < nbrs.length; i++) set.add(nbrs[i]);
    return set;
  }

  function getEffectiveColoring(activeNodeColor = nodeColor, forceBipartite = showBipartite, targetN = n, targetAdj = adj) {
    if (activeNodeColor === 'bipartite' || (activeNodeColor === 'plain' && forceBipartite)) {
      if (Array.isArray(bipartiteColoring) && bipartiteColoring.length === targetN) {
        return bipartiteColoring;
      }
      return computeBipartiteColoring(targetN, targetAdj);
    }
    return null;
  }

  function computeNodeRadii(targetN, targetAdj, baseR, sizeMode, degOverride, eccOverride) {
    const radii = new Array(targetN).fill(baseR);
    if (targetN === 0 || sizeMode === 'uniform') return radii;

    if (sizeMode === 'degree') {
      const degs =
        Array.isArray(degOverride) && degOverride.length === targetN
          ? degOverride
          : targetAdj.map((nbrs) => nbrs.length);
      let minD = Infinity;
      let maxD = -Infinity;
      for (let i = 0; i < targetN; i++) {
        if (degs[i] < minD) minD = degs[i];
        if (degs[i] > maxD) maxD = degs[i];
      }
      const span = maxD - minD;
      if (span <= 0) return radii;
      for (let i = 0; i < targetN; i++) {
        const t = (degs[i] - minD) / span;
        radii[i] = baseR * (0.78 + 0.64 * t);
      }
      return radii;
    }

    if (sizeMode === 'eccentricity') {
      const ecc =
        Array.isArray(eccOverride) && eccOverride.length === targetN
          ? eccOverride
          : computeEccentricities(targetN, targetAdj);
      let minE = Infinity;
      let maxE = -Infinity;
      for (let i = 0; i < targetN; i++) {
        if (Number.isFinite(ecc[i])) {
          if (ecc[i] < minE) minE = ecc[i];
          if (ecc[i] > maxE) maxE = ecc[i];
        }
      }
      const span = maxE - minE;
      if (!Number.isFinite(minE) || span <= 0) return radii;
      for (let i = 0; i < targetN; i++) {
        if (!Number.isFinite(ecc[i])) {
          radii[i] = baseR * 0.85;
        } else {
          // Smaller eccentricity (more central) -> subtly larger node
          const t = 1 - (ecc[i] - minE) / span;
          radii[i] = baseR * (0.78 + 0.60 * t);
        }
      }
      return radii;
    }
    return radii;
  }

  function computeNodeStyles(targetN, targetAdj, colorMode, forceBipartite, bipOverride, chrOverride, degOverride) {
    const styles = Array.from({ length: targetN }, () => ({
      fill: PALETTE.vertexFill,
      stroke: PALETTE.vertexStroke,
      isTeal: false,
    }));
    if (targetN === 0) return styles;

    const effectiveMode = colorMode === 'plain' && forceBipartite ? 'bipartite' : colorMode;

    if (effectiveMode === 'bipartite') {
      const col =
        Array.isArray(bipOverride) && bipOverride.length === targetN
          ? bipOverride
          : computeBipartiteColoring(targetN, targetAdj);
      if (col) {
        for (let i = 0; i < targetN; i++) {
          if (col[i] === 0) {
            styles[i] = { fill: PALETTE.accentFill, stroke: PALETTE.accent, isTeal: false };
          } else {
            styles[i] = { fill: PALETTE.tealFill, stroke: PALETTE.teal, isTeal: true };
          }
        }
      }
      return styles;
    }

    if (effectiveMode === 'chromatic') {
      const col =
        Array.isArray(chrOverride) && chrOverride.length === targetN
          ? chrOverride
          : computeGreedyColoring(targetN, targetAdj);
      for (let i = 0; i < targetN; i++) {
        const swatch = DISCRETE_PALETTE[Math.max(0, col[i]) % DISCRETE_PALETTE.length];
        styles[i] = { fill: swatch.fill, stroke: swatch.stroke, isTeal: false };
      }
      return styles;
    }

    if (effectiveMode === 'degree') {
      const degs =
        Array.isArray(degOverride) && degOverride.length === targetN
          ? degOverride
          : targetAdj.map((nbrs) => nbrs.length);
      let minD = Infinity;
      let maxD = -Infinity;
      for (let i = 0; i < targetN; i++) {
        if (degs[i] < minD) minD = degs[i];
        if (degs[i] > maxD) maxD = degs[i];
      }
      const span = Math.max(1, maxD - minD);
      for (let i = 0; i < targetN; i++) {
        const t = maxD === minD ? 0.5 : (degs[i] - minD) / span;
        const idx = Math.min(SEQ_RAMP.length - 1, Math.floor(t * SEQ_RAMP.length));
        const swatch = SEQ_RAMP[idx];
        styles[i] = { fill: swatch.fill, stroke: swatch.stroke, isTeal: false };
      }
      return styles;
    }

    if (effectiveMode === 'core') {
      const cores = computeCoreNumbers(targetN, targetAdj);
      let minC = Infinity;
      let maxC = -Infinity;
      for (let i = 0; i < targetN; i++) {
        if (cores[i] < minC) minC = cores[i];
        if (cores[i] > maxC) maxC = cores[i];
      }
      const span = Math.max(1, maxC - minC);
      for (let i = 0; i < targetN; i++) {
        const t = maxC === minC ? 0.5 : (cores[i] - minC) / span;
        const idx = Math.min(SEQ_RAMP.length - 1, Math.floor(t * SEQ_RAMP.length));
        const swatch = SEQ_RAMP[idx];
        styles[i] = { fill: swatch.fill, stroke: swatch.stroke, isTeal: false };
      }
      return styles;
    }

    return styles;
  }

  /** Leave out display modes that a sample of the edges would get wrong. */
  function usableNodeModes(size, color, forceBipartite) {
    if (!thinned) return { size, color, forceBipartite };
    const colorOk = color === 'plain' || color === 'degree' || (color === 'bipartite' && bipartiteColoring);
    return {
      size: size === 'eccentricity' ? 'uniform' : size,
      color: colorOk ? color : 'plain',
      forceBipartite: forceBipartite && bipartiteColoring !== null,
    };
  }

  function applyGridVisibility() {
    if (!container || !container.dataset) return;
    container.dataset.grid = showGrid ? 'true' : 'false';
    if (container.classList) {
      container.classList.toggle('no-grid', !showGrid);
    }
  }

  function drawScene(targetCtx, w, h, options = {}) {
    const isExport = !!options.isExport;
    const screenPos = new Array(n);
    for (let i = 0; i < n; i++) {
      screenPos[i] = options.toScreen
        ? options.toScreen(positions[i].x, positions[i].y)
        : worldToScreen(positions[i].x, positions[i].y);
    }

    if (options.background) {
      targetCtx.fillStyle = options.background;
      targetCtx.fillRect(0, 0, w, h);
    } else {
      targetCtx.clearRect(0, 0, w, h);
    }

    if (n === 0) return;

    const focusVertex = isExport ? null : hovered !== null ? hovered : selected;
    const focusSet = focusVertex !== null ? getClosedNeighborhood(focusVertex) : null;
    const nodeModes = usableNodeModes(
      options.nodeSize ?? nodeSize,
      options.nodeColor ?? nodeColor,
      options.showBipartite ?? showBipartite
    );
    const activeEdgeStyle = options.edgeStyle ?? edgeStyle;
    const drawLabels = options.showLabels ?? showLabels;
    const drawBridges = options.showBridges ?? showBridges;

    const edgeAlpha = baseEdgeAlpha(n, edges.length);
    const widths = getEdgeWidths(activeEdgeStyle, edges.length);
    const baseR = options.nodeRadius ?? getEffectiveRadius();
    let looks = isExport ? null : nodeLooks;
    if (!looks) {
      looks = {
        scale: computeNodeRadii(n, adj, 1, nodeModes.size, providedDegrees, providedEccentricities),
        styles: computeNodeStyles(
          n,
          adj,
          nodeModes.color,
          nodeModes.forceBipartite,
          bipartiteColoring,
          chromaticColors,
          providedDegrees
        ),
      };
      if (!isExport) nodeLooks = looks;
    }
    const nodeStyles = looks.styles;

    // 1. Edges
    targetCtx.lineCap = 'round';
    const batchEdges = edges.length > 2000;
    if (batchEdges) {
      // One path per few hundred edges is far faster than one per edge.
      targetCtx.save();
      targetCtx.strokeStyle = PALETTE.edge;
      targetCtx.globalAlpha = focusVertex !== null ? Math.min(edgeAlpha, PALETTE.edgeDimAlpha) : edgeAlpha;
      targetCtx.lineWidth = widths.base;
      for (let i = 0; i < edges.length; i += 200) {
        targetCtx.beginPath();
        for (let e = i; e < Math.min(i + 200, edges.length); e++) {
          const [u, v] = edges[e];
          targetCtx.moveTo(screenPos[u].x, screenPos[u].y);
          targetCtx.lineTo(screenPos[v].x, screenPos[v].y);
        }
        targetCtx.stroke();
      }
      targetCtx.restore();
    }
    for (let i = 0; i < edges.length; i++) {
      const [u, v] = edges[i];
      if (batchEdges && u !== focusVertex && v !== focusVertex && !(drawBridges && bridgeSet.size > 0)) continue;
      const pu = screenPos[u];
      const pv = screenPos[v];
      const isBridge = drawBridges && bridgeSet.has(edgeKey(u, v));
      const isIncident = focusVertex !== null && (u === focusVertex || v === focusVertex);
      if (batchEdges && !isBridge && !isIncident) continue;

      targetCtx.save();
      if (isIncident) {
        targetCtx.strokeStyle = isBridge ? PALETTE.bridge : PALETTE.accent;
        targetCtx.globalAlpha = 0.96;
        targetCtx.lineWidth = isBridge ? widths.bridge + 0.3 : widths.incident;
      } else if (isBridge) {
        targetCtx.strokeStyle = PALETTE.bridge;
        targetCtx.globalAlpha = focusVertex !== null ? 0.35 : 0.92;
        targetCtx.lineWidth = widths.bridge;
      } else {
        targetCtx.strokeStyle = PALETTE.edge;
        targetCtx.globalAlpha = focusVertex !== null ? PALETTE.edgeDimAlpha : edgeAlpha;
        targetCtx.lineWidth = widths.base;
      }

      if (isBridge) {
        targetCtx.setLineDash([5, 4]);
      }

      targetCtx.beginPath();
      targetCtx.moveTo(pu.x, pu.y);
      targetCtx.lineTo(pv.x, pv.y);
      targetCtx.stroke();
      targetCtx.restore();
    }

    // 2. Edit-mode rubber-band preview line
    if (!isExport && mode === 'edit' && editSource !== null && pointerScreen) {
      const ps = screenPos[editSource];
      if (ps) {
        targetCtx.save();
        targetCtx.strokeStyle = PALETTE.accent;
        targetCtx.globalAlpha = 0.65;
        targetCtx.lineWidth = 1.5;
        targetCtx.setLineDash([4, 4]);
        targetCtx.beginPath();
        targetCtx.moveTo(ps.x, ps.y);
        targetCtx.lineTo(pointerScreen.x, pointerScreen.y);
        targetCtx.stroke();
        targetCtx.restore();
      }
    }

    // 3. Vertices
    targetCtx.textAlign = 'center';
    targetCtx.textBaseline = 'middle';

    for (let i = 0; i < n; i++) {
      const p = screenPos[i];
      const r = baseR * looks.scale[i];
      const style = nodeStyles[i];
      const isHovered = !isExport && hovered === i;
      const isSelected = !isExport && selected === i;
      const isEditSrc = !isExport && mode === 'edit' && editSource === i;
      const isDimmed = focusSet !== null && !focusSet.has(i);

      let fill = style.fill;
      let stroke = style.stroke;
      let lineWidth = Math.min(1.5, r * 0.4);
      const labelColor = PALETTE.ink;

      if (isHovered || isSelected || isEditSrc) {
        fill = style.isTeal ? PALETTE.tealFill : PALETTE.accentFill;
        stroke = style.isTeal && !isSelected && !isEditSrc ? PALETTE.teal : PALETTE.accent;
        lineWidth = 2.1;
      }

      targetCtx.save();
      targetCtx.globalAlpha = isDimmed ? 0.32 : 1;

      // Subtle dashed outer ring for edit-mode source vertex
      if (isEditSrc) {
        targetCtx.save();
        targetCtx.strokeStyle = PALETTE.accent;
        targetCtx.lineWidth = 1.25;
        targetCtx.setLineDash([3, 3]);
        targetCtx.beginPath();
        targetCtx.arc(p.x, p.y, r + 4.5, 0, Math.PI * 2);
        targetCtx.stroke();
        targetCtx.restore();
      } else if (isSelected) {
        targetCtx.save();
        targetCtx.strokeStyle = PALETTE.accent;
        targetCtx.globalAlpha = 0.45;
        targetCtx.lineWidth = 1.25;
        targetCtx.beginPath();
        targetCtx.arc(p.x, p.y, r + 3.5, 0, Math.PI * 2);
        targetCtx.stroke();
        targetCtx.restore();
      }

      targetCtx.beginPath();
      targetCtx.arc(p.x, p.y, r, 0, Math.PI * 2);
      targetCtx.fillStyle = fill;
      targetCtx.fill();
      targetCtx.lineWidth = lineWidth;
      targetCtx.strokeStyle = stroke;
      targetCtx.stroke();

      const fontSize = drawLabels ? labelFontSize(n, r, 13) : 0;
      if (fontSize > 0) {
        targetCtx.font = `500 ${fontSize}px ${MONO_FONT}`;
        targetCtx.fillStyle = labelColor;
        // Slight vertical nudge (+0.5px) improves visual centering for digits
        targetCtx.fillText(String(i), p.x, p.y + 0.5);
      }

      targetCtx.restore();
    }
  }

  function render() {
    if (destroyed || !ctx) return;
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    drawScene(ctx, width, height, { isExport: false });
  }

  function updateCursor() {
    if (dragKind === 'vertex') {
      canvas.style.cursor = 'grabbing';
    } else if (dragKind === 'pan') {
      canvas.style.cursor = 'grabbing';
    } else if (hovered !== null) {
      canvas.style.cursor = mode === 'edit' ? 'crosshair' : 'grab';
    } else {
      canvas.style.cursor = mode === 'edit' ? 'crosshair' : 'default';
    }
  }

  function resize() {
    if (destroyed) return;
    const rect = container.getBoundingClientRect();
    const newW = Math.max(1, Math.round(rect.width));
    const newH = Math.max(1, Math.round(rect.height));
    const newDpr = Math.max(1, Math.min(3, window.devicePixelRatio || 1));

    if (newW !== width || newH !== height || newDpr !== dpr || canvas.width !== Math.round(newW * newDpr)) {
      width = newW;
      height = newH;
      dpr = newDpr;
      canvas.width = Math.round(width * dpr);
      canvas.height = Math.round(height * dpr);
      render();
    }
  }

  function fitToView(padding = 48) {
    if (n === 0 || positions.length !== n) {
      zoom = 1;
      panX = 0;
      panY = 0;
      scheduleRender();
      return;
    }

    let minX = Infinity;
    let maxX = -Infinity;
    let minY = Infinity;
    let maxY = -Infinity;
    for (let i = 0; i < n; i++) {
      const p = positions[i];
      if (p.x < minX) minX = p.x;
      if (p.x > maxX) maxX = p.x;
      if (p.y < minY) minY = p.y;
      if (p.y > maxY) maxY = p.y;
    }

    const spanX = Math.max(maxX - minX, 0.25);
    const spanY = Math.max(maxY - minY, 0.25);
    const base = getBaseScale();
    const availW = Math.max(60, width - padding * 2);
    const availH = Math.max(60, height - padding * 2);

    const targetZoom = Math.min(availW / (spanX * base), availH / (spanY * base));
    zoom = Math.max(MIN_ZOOM, Math.min(getMaxZoom(), targetZoom));

    const cx = (minX + maxX) / 2;
    const cy = (minY + maxY) / 2;
    const s = base * zoom;
    panX = -cx * s;
    panY = -cy * s;
    scheduleRender();
  }

  function resetView() {
    zoom = 1;
    panX = 0;
    panY = 0;
    scheduleRender();
  }

  function zoomBy(factor, anchorX = width / 2, anchorY = height / 2) {
    const prevZoom = zoom;
    const nextZoom = Math.max(MIN_ZOOM, Math.min(getMaxZoom(), prevZoom * factor));
    if (nextZoom === prevZoom) return;

    const world = screenToWorld(anchorX, anchorY);
    zoom = nextZoom;
    const s = getBaseScale() * zoom;
    panX = anchorX - width / 2 - world.x * s;
    panY = anchorY - height / 2 - world.y * s;
    scheduleRender();
  }

  // Pointer & wheel event handlers
  function getLocalPoint(ev) {
    const rect = canvas.getBoundingClientRect();
    return {
      x: ev.clientX - rect.left,
      y: ev.clientY - rect.top,
    };
  }

  /** Where each finger touches the canvas, by pointer. */
  const fingers = new Map();

  /** Keep the page still if the touch moves a vertex or uses two fingers. */
  function onTouchStart(ev) {
    const pt = getLocalPoint(ev.touches[0]);
    if (ev.touches.length > 1 || hitTestVertex(pt.x, pt.y) !== null) ev.preventDefault();
  }

  /** Middle and distance of the two fingers. */
  function pinchOf([a, b]) {
    return { x: (a.x + b.x) / 2, y: (a.y + b.y) / 2, size: Math.max(1, Math.hypot(a.x - b.x, a.y - b.y)) };
  }

  /** Two fingers move and zoom the view. */
  function onPinchMove(pt, id) {
    const before = pinchOf([...fingers.values()]);
    fingers.set(id, pt);
    const after = pinchOf([...fingers.values()]);
    panX += after.x - before.x;
    panY += after.y - before.y;
    zoomBy(after.size / before.size, after.x, after.y);
    scheduleRender();
  }

  function onPointerDown(ev) {
    if (ev.button !== 0 && ev.pointerType === 'mouse') return;
    cancelAnim();
    const pt = getLocalPoint(ev);
    if (ev.pointerType === 'touch') {
      if (ev.isPrimary) fingers.clear();
      fingers.set(ev.pointerId, pt);
      if (fingers.size > 1) {
        activePointerId = null;
        dragKind = null;
        dragVertex = -1;
        return;
      }
    }
    pointerScreen = pt;
    activePointerId = ev.pointerId;
    dragStartX = pt.x;
    dragStartY = pt.y;
    dragMoved = false;

    const hit = hitTestVertex(pt.x, pt.y);
    if (hit !== null) {
      dragKind = 'vertex';
      dragVertex = hit;
    } else {
      dragKind = 'pan';
      dragVertex = -1;
      panStartX = panX;
      panStartY = panY;
    }

    try {
      canvas.setPointerCapture(ev.pointerId);
    } catch {
      // ignore if capture unsupported
    }
    updateCursor();
  }

  function onPointerMove(ev) {
    const pt = getLocalPoint(ev);
    pointerScreen = pt;
    if (fingers.size > 1) {
      if (fingers.size === 2 && fingers.has(ev.pointerId)) onPinchMove(pt, ev.pointerId);
      return;
    }

    if (activePointerId === ev.pointerId && dragKind) {
      const dx = pt.x - dragStartX;
      const dy = pt.y - dragStartY;
      if (!dragMoved && dx * dx + dy * dy > DRAG_THRESHOLD_PX * DRAG_THRESHOLD_PX) {
        dragMoved = true;
      }

      if (dragKind === 'vertex' && dragVertex >= 0 && dragVertex < n) {
        if (dragMoved) {
          const w = screenToWorld(pt.x, pt.y);
          positions[dragVertex] = { x: w.x, y: w.y };
          scheduleRender();
        }
      } else if (dragKind === 'pan' && dragMoved) {
        panX = panStartX + dx;
        panY = panStartY + dy;
        scheduleRender();
      }
      return;
    }

    // Hover tracking
    const hit = hitTestVertex(pt.x, pt.y);
    if (hit !== hovered) {
      hovered = hit;
      updateCursor();
      scheduleRender();
      if (typeof cb.onHover === 'function') cb.onHover(hovered);
    } else if (mode === 'edit' && editSource !== null) {
      scheduleRender();
    }
  }

  function onPointerUp(ev) {
    fingers.delete(ev.pointerId);
    if (activePointerId !== ev.pointerId) return;
    const pt = getLocalPoint(ev);
    const wasMoved = dragMoved;
    const kind = dragKind;
    const v = dragVertex;

    activePointerId = null;
    dragKind = null;
    dragVertex = -1;
    dragMoved = false;

    try {
      canvas.releasePointerCapture(ev.pointerId);
    } catch {
      // ignore
    }

    if (!wasMoved) {
      if (kind === 'vertex' && v >= 0 && v < n) {
        if (mode === 'edit') {
          if (editSource === null) {
            editSource = v;
            selected = v;
            if (typeof cb.onSelect === 'function') cb.onSelect(v);
          } else if (editSource === v) {
            editSource = null;
            selected = null;
            if (typeof cb.onSelect === 'function') cb.onSelect(null);
          } else {
            const u = editSource;
            editSource = null;
            selected = v;
            if (typeof cb.onToggleEdge === 'function') cb.onToggleEdge(u, v);
            if (typeof cb.onSelect === 'function') cb.onSelect(v);
          }
        } else {
          selected = selected === v ? null : v;
          if (typeof cb.onSelect === 'function') cb.onSelect(selected);
        }
        scheduleRender();
      } else if (kind === 'pan') {
        const hit = hitTestVertex(pt.x, pt.y);
        if (hit === null && (selected !== null || editSource !== null)) {
          selected = null;
          editSource = null;
          if (typeof cb.onSelect === 'function') cb.onSelect(null);
          scheduleRender();
        }
      }
    }

    updateCursor();
  }

  function onPointerCancel(ev) {
    fingers.delete(ev.pointerId);
    if (activePointerId !== ev.pointerId) return;
    activePointerId = null;
    dragKind = null;
    dragVertex = -1;
    dragMoved = false;
    updateCursor();
  }

  function onPointerLeave() {
    pointerScreen = null;
    if (dragKind) return;
    if (hovered !== null) {
      hovered = null;
      updateCursor();
      scheduleRender();
      if (typeof cb.onHover === 'function') cb.onHover(null);
    } else if (mode === 'edit' && editSource !== null) {
      scheduleRender();
    }
  }

  function onWheel(ev) {
    ev.preventDefault();
    const pt = getLocalPoint(ev);
    const delta = ev.deltaY;
    const factor = delta < 0 ? 1.12 : 1 / 1.12;
    zoomBy(factor, pt.x, pt.y);
  }

  function onDoubleClick(ev) {
    const pt = getLocalPoint(ev);
    if (hitTestVertex(pt.x, pt.y) === null) {
      fitToView();
    }
  }

  canvas.addEventListener('touchstart', onTouchStart, { passive: false });
  canvas.addEventListener('pointerdown', onPointerDown);
  canvas.addEventListener('pointermove', onPointerMove);
  canvas.addEventListener('pointerup', onPointerUp);
  canvas.addEventListener('pointercancel', onPointerCancel);
  canvas.addEventListener('pointerleave', onPointerLeave);
  canvas.addEventListener('wheel', onWheel, { passive: false });
  canvas.addEventListener('dblclick', onDoubleClick);

  const resizeObserver =
    typeof ResizeObserver === 'function' ? new ResizeObserver(() => resize()) : null;
  if (resizeObserver) resizeObserver.observe(container);
  window.addEventListener('resize', resize);

  // Initial sizing
  applyGridVisibility();
  resize();

  // Helper to apply options object
  function applyOptions(opts = {}) {
    nodeLooks = null;
    if (typeof opts.showLabels === 'boolean') showLabels = opts.showLabels;
    if (typeof opts.showBridges === 'boolean') showBridges = opts.showBridges;
    if (typeof opts.showBipartite === 'boolean') showBipartite = opts.showBipartite;
    if (typeof opts.showGrid === 'boolean') {
      showGrid = opts.showGrid;
      applyGridVisibility();
    }
    if (typeof opts.nodeSize === 'string') {
      if (['uniform', 'degree', 'eccentricity'].includes(opts.nodeSize)) nodeSize = opts.nodeSize;
    }
    if (typeof opts.nodeColor === 'string') {
      if (['plain', 'bipartite', 'degree', 'chromatic', 'core'].includes(opts.nodeColor)) nodeColor = opts.nodeColor;
    }
    if (typeof opts.edgeStyle === 'string') {
      if (['hairline', 'medium', 'bold'].includes(opts.edgeStyle)) edgeStyle = opts.edgeStyle;
    }
    if (typeof opts.mode === 'string') {
      mode = opts.mode === 'edit' ? 'edit' : 'view';
      if (mode !== 'edit') editSource = null;
    }
    if ('bridges' in opts) {
      bridgeSet = normalizeBridgeSet(opts.bridges);
    }
    if ('invariants' in opts && opts.invariants) {
      const inv = opts.invariants;
      if (!('bridges' in opts) && inv.bridges) {
        bridgeSet = normalizeBridgeSet(inv.bridges);
      }
      if (!('coloring' in opts) && !('bipartiteColoring' in opts)) {
        const c = inv.colorClasses || inv.bipartiteColoring || inv.coloring || null;
        if (Array.isArray(c) && c.length === n) bipartiteColoring = c;
      }
      if (!('chromaticColors' in opts) && Array.isArray(inv.chromaticColors) && inv.chromaticColors.length === n) {
        chromaticColors = inv.chromaticColors;
      }
      if (!('degrees' in opts) && Array.isArray(inv.degrees) && inv.degrees.length === n) {
        providedDegrees = inv.degrees;
      }
      if (!('eccentricities' in opts) && Array.isArray(inv.eccentricities) && inv.eccentricities.length === n) {
        providedEccentricities = inv.eccentricities;
      }
    }
    if ('coloring' in opts) {
      bipartiteColoring = Array.isArray(opts.coloring) ? opts.coloring : null;
    } else if ('bipartiteColoring' in opts) {
      bipartiteColoring = Array.isArray(opts.bipartiteColoring) ? opts.bipartiteColoring : null;
    } else if ('partition' in opts) {
      bipartiteColoring = Array.isArray(opts.partition) ? opts.partition : null;
    }
    if ('chromaticColors' in opts) {
      chromaticColors = Array.isArray(opts.chromaticColors) ? opts.chromaticColors : null;
    }
    if ('degrees' in opts) {
      providedDegrees = Array.isArray(opts.degrees) ? opts.degrees : null;
    }
    if ('eccentricities' in opts) {
      providedEccentricities = Array.isArray(opts.eccentricities) ? opts.eccentricities : null;
    }
    if ('embedding' in opts) {
      spectralEmbedding = opts.embedding || null;
    } else if ('spectralCoords' in opts) {
      spectralEmbedding = opts.spectralCoords || null;
    }
    if ('canonicalCoords' in opts) {
      canonicalCoords = opts.canonicalCoords || null;
    }
  }

  // Public API
  function setGraph(nextGraph, opts = {}) {
    const prevN = n;
    const prevLayout = layout;
    graph = nextGraph || null;
    n = getVertexCount(graph);
    edges = getEdges(graph, n);
    adj = buildAdjacency(n, edges);
    thinned = graph?.adj instanceof Uint32Array && edges.length >= MAX_DRAWN_EDGES;
    nodeLooks = null;

    // Reset cached per-graph metadata unless supplied
    if (!('bridges' in opts) && !(opts.invariants && opts.invariants.bridges)) {
      bridgeSet = new Set();
    }
    if (
      !('coloring' in opts) &&
      !('bipartiteColoring' in opts) &&
      !('partition' in opts) &&
      !(opts.invariants && (opts.invariants.colorClasses || opts.invariants.bipartiteColoring || opts.invariants.coloring))
    ) {
      bipartiteColoring = null;
    }
    if (!('embedding' in opts) && !('spectralCoords' in opts)) {
      spectralEmbedding = null;
    }
    if (!('canonicalCoords' in opts)) {
      canonicalCoords = null;
    }
    if (!('chromaticColors' in opts) && !(opts.invariants && Array.isArray(opts.invariants.chromaticColors))) {
      chromaticColors = null;
    }
    if (!('degrees' in opts) && !(opts.invariants && Array.isArray(opts.invariants.degrees))) {
      providedDegrees = null;
    }
    if (!('eccentricities' in opts) && !(opts.invariants && Array.isArray(opts.invariants.eccentricities))) {
      providedEccentricities = null;
    }

    applyOptions(opts);

    if (typeof opts.layout === 'string') {
      layout = opts.layout;
    }

    if (selected !== null && selected >= n) selected = null;
    if (hovered !== null && hovered >= n) hovered = null;
    if (editSource !== null && editSource >= n) editSource = null;

    const shouldPreserve =
      opts.preservePositions === true ||
      (opts.preservePositions !== false && prevN === n && positions.length === n && prevLayout === layout && !opts.relayout);

    if (shouldPreserve) {
      scheduleRender();
    } else {
      const targetPts = computeLayoutPositions(layout, n, edges, adj);
      const shouldAnimate = opts.animate === true && prevN === n && positions.length === n;
      animateTo(targetPts, shouldAnimate);
      if (!shouldAnimate) {
        resetView();
      }
    }
    updateCursor();
  }

  function setLayout(nextLayout, opts = {}) {
    const valid = ['canonical', 'auto', 'circle', 'bipartite', 'spectral'];
    const target = valid.includes(nextLayout) ? nextLayout : 'auto';
    if ('embedding' in opts) spectralEmbedding = opts.embedding || null;
    if ('canonicalCoords' in opts) canonicalCoords = opts.canonicalCoords || null;
    if ('coloring' in opts) bipartiteColoring = opts.coloring || null;
    if (target === layout && !opts.force) return;
    layout = target;
    const targetPts = computeLayoutPositions(layout, n, edges, adj);
    animateTo(targetPts, opts.animate !== false);
  }

  function relayout(opts = {}) {
    const targetPts = computeLayoutPositions(layout, n, edges, adj);
    animateTo(targetPts, opts.animate !== false);
  }

  function setMode(nextMode) {
    mode = nextMode === 'edit' ? 'edit' : 'view';
    if (mode !== 'edit') editSource = null;
    updateCursor();
    scheduleRender();
  }

  function setOptions(opts = {}) {
    applyOptions(opts);
    updateCursor();
    scheduleRender();
  }

  function setOverlay(name, value) {
    const flag = !!value;
    nodeLooks = null;
    if (name === 'labels') showLabels = flag;
    else if (name === 'bridges') showBridges = flag;
    else if (name === 'bipartite') showBipartite = flag;
    scheduleRender();
  }

  function setSelected(v) {
    selected = v !== null && v !== undefined && v >= 0 && v < n ? v : null;
    scheduleRender();
  }

  function clearSelection() {
    selected = null;
    editSource = null;
    scheduleRender();
  }

  function getPositions() {
    return positions.map((p) => ({ x: p.x, y: p.y }));
  }

  function exportSVG(targetGraph, opts = {}) {
    const gUse = targetGraph || graph;
    const useCurrent = !targetGraph || targetGraph === graph;
    const expN = useCurrent ? n : getVertexCount(gUse);
    const expEdges = useCurrent ? edges : getEdges(gUse, expN);
    const expAdj = useCurrent ? adj : buildAdjacency(expN, expEdges);
    const expPos =
      useCurrent && positions.length === expN
        ? positions
        : computeLayoutPositions(opts.layout || layout, expN, expEdges, expAdj);

    const svgW = opts.width || 640;
    const svgH = opts.height || 480;
    const pad = opts.padding ?? 48;
    const drawLabels = opts.showLabels ?? showLabels;
    const drawBridges = opts.showBridges ?? showBridges;
    const expBridges = opts.bridges ? normalizeBridgeSet(opts.bridges) : bridgeSet;
    const nodeModes = usableNodeModes(
      opts.nodeSize ?? nodeSize,
      opts.nodeColor ?? nodeColor,
      opts.showBipartite ?? showBipartite
    );
    const activeEdgeStyle = opts.edgeStyle ?? edgeStyle;
    const expDegrees = opts.degrees ?? (useCurrent ? providedDegrees : null);
    const expEcc = opts.eccentricities ?? (useCurrent ? providedEccentricities : null);
    const expChromatic = opts.chromaticColors ?? (useCurrent ? chromaticColors : null);
    const expBip = opts.coloring ?? (useCurrent ? bipartiteColoring : null);

    // Fit coordinates into export box
    let minX = Infinity;
    let maxX = -Infinity;
    let minY = Infinity;
    let maxY = -Infinity;
    for (let i = 0; i < expN; i++) {
      const p = expPos[i];
      if (p.x < minX) minX = p.x;
      if (p.x > maxX) maxX = p.x;
      if (p.y < minY) minY = p.y;
      if (p.y > maxY) maxY = p.y;
    }
    if (expN === 0) {
      minX = -1;
      maxX = 1;
      minY = -1;
      maxY = 1;
    }
    const spanX = Math.max(maxX - minX, 1e-4);
    const spanY = Math.max(maxY - minY, 1e-4);
    const scale = Math.min((svgW - pad * 2) / spanX, (svgH - pad * 2) / spanY);
    const cx = (minX + maxX) / 2;
    const cy = (minY + maxY) / 2;

    const mapPt = (p) => ({
      x: svgW / 2 + (p.x - cx) * scale,
      y: svgH / 2 + (p.y - cy) * scale,
    });

    const baseR = opts.nodeRadius ?? baseNodeRadius(expN);
    const nodeRadii = computeNodeRadii(expN, expAdj, baseR, nodeModes.size, expDegrees, expEcc);
    const nodeStyles = computeNodeStyles(
      expN,
      expAdj,
      nodeModes.color,
      nodeModes.forceBipartite,
      expBip,
      expChromatic,
      expDegrees
    );
    const edgeAlpha = baseEdgeAlpha(expN, expEdges.length);
    const widths = getEdgeWidths(activeEdgeStyle, expEdges.length);

    const lines = [
      `<?xml version="1.0" encoding="UTF-8"?>`,
      `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${svgW} ${svgH}" width="${svgW}" height="${svgH}">`,
      `  <rect width="100%" height="100%" fill="${PALETTE.bgExport}"/>`,
      `  <g stroke-linecap="round">`,
    ];

    for (let i = 0; i < expEdges.length; i++) {
      const [u, v] = expEdges[i];
      const pu = mapPt(expPos[u]);
      const pv = mapPt(expPos[v]);
      const isBridge = drawBridges && expBridges.has(edgeKey(u, v));
      const stroke = isBridge ? PALETTE.bridge : PALETTE.edge;
      const opacity = isBridge ? '0.92' : edgeAlpha.toFixed(2);
      const sw = isBridge ? widths.bridge.toFixed(2) : widths.base.toFixed(2);
      const dash = isBridge ? ' stroke-dasharray="5 4"' : '';
      lines.push(
        `    <line x1="${pu.x.toFixed(2)}" y1="${pu.y.toFixed(2)}" x2="${pv.x.toFixed(2)}" y2="${pv.y.toFixed(2)}" stroke="${stroke}" stroke-opacity="${opacity}" stroke-width="${sw}"${dash}/>`
      );
    }

    lines.push(`  </g>`);
    lines.push(`  <g font-family="${escapeXML(MONO_FONT)}" font-weight="500" text-anchor="middle" dominant-baseline="central">`);

    for (let i = 0; i < expN; i++) {
      const p = mapPt(expPos[i]);
      const r = nodeRadii[i];
      const style = nodeStyles[i];
      const fontSize = drawLabels ? labelFontSize(expN, r, 12.5) : 0;
      lines.push(
        `    <circle cx="${p.x.toFixed(2)}" cy="${p.y.toFixed(2)}" r="${r.toFixed(2)}" fill="${style.fill}" stroke="${style.stroke}" stroke-width="${Math.min(1.5, r * 0.4).toFixed(2)}"/>`
      );
      if (fontSize > 0) {
        lines.push(
          `    <text x="${p.x.toFixed(2)}" y="${(p.y + 0.4).toFixed(2)}" font-size="${fontSize.toFixed(1)}" fill="${PALETTE.ink}">${i}</text>`
        );
      }
    }

    lines.push(`  </g>`);
    lines.push(`</svg>`);
    return lines.join('\n');
  }

  function exportPNG(opts = {}) {
    const scale = opts.scale ?? 2;
    const outW = opts.width ?? width;
    const outH = opts.height ?? height;
    const off = document.createElement('canvas');
    off.width = Math.max(1, Math.round(outW * scale));
    off.height = Math.max(1, Math.round(outH * scale));
    const octx = off.getContext('2d');
    octx.setTransform(scale, 0, 0, scale, 0, 0);

    const sx = outW / Math.max(1, width);
    const sy = outH / Math.max(1, height);
    drawScene(octx, outW, outH, {
      isExport: true,
      background: opts.transparent ? null : PALETTE.bgExport,
      toScreen: (wx, wy) => {
        const p = worldToScreen(wx, wy);
        return { x: p.x * sx, y: p.y * sy };
      },
      showLabels: opts.showLabels,
      showBridges: opts.showBridges,
      showBipartite: opts.showBipartite,
      nodeSize: opts.nodeSize,
      nodeColor: opts.nodeColor,
      edgeStyle: opts.edgeStyle,
      nodeRadius: opts.nodeRadius,
    });
    return off.toDataURL('image/png');
  }

  function getState() {
    return {
      n,
      m: edges.length,
      layout,
      mode,
      selected,
      hovered,
      editSource,
      zoom,
      panX,
      panY,
      showLabels,
      showBridges,
      showBipartite,
      showGrid,
      nodeSize,
      nodeColor,
      edgeStyle,
    };
  }

  function destroy() {
    destroyed = true;
    cancelAnim();
    if (renderRaf) {
      cancelAnimationFrame(renderRaf);
      renderRaf = 0;
    }
    if (resizeObserver) resizeObserver.disconnect();
    window.removeEventListener('resize', resize);
    canvas.removeEventListener('touchstart', onTouchStart);
    canvas.removeEventListener('pointerdown', onPointerDown);
    canvas.removeEventListener('pointermove', onPointerMove);
    canvas.removeEventListener('pointerup', onPointerUp);
    canvas.removeEventListener('pointercancel', onPointerCancel);
    canvas.removeEventListener('pointerleave', onPointerLeave);
    canvas.removeEventListener('wheel', onWheel);
    canvas.removeEventListener('dblclick', onDoubleClick);
    if (ownsCanvas && canvas.parentNode) {
      canvas.parentNode.removeChild(canvas);
    }
  }

  return {
    setGraph,
    setLayout,
    relayout,
    setMode,
    setOptions,
    setOverlay,
    setSelected,
    clearSelection,
    fitToView,
    resetView,
    zoomBy,
    getPositions,
    exportSVG,
    exportPNG,
    resize,
    destroy,
    getState,
  };
}
