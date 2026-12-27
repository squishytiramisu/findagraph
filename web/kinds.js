/**
 * The Kinds view: graphs that are not simple. The engine reads them, searches for them, places
 * them and computes their properties; this file fills the form and draws.
 */

import { fmtMs, fmtNum } from './format.js';
import { attachSuggestions, formulaWords } from './formula_input.js';
import { createEvaluator } from './props_client.js';
import { renderPropertyList, renderValue, withNames } from './props_view.js';
import { createSearcher } from './synth_client.js';
import {
  isWasmReady,
  wasmCheckFormula,
  wasmDefaultLabels,
  wasmEvalFormula,
  wasmListKinds,
  wasmListProperties,
  wasmListVocabulary,
  wasmViewStructure,
} from './wasm_bridge.js';

const $ = (id) => document.getElementById(id);

/* -------------------------------------------------------------------------- */
/*  Drawing                                                                   */
/* -------------------------------------------------------------------------- */

const INK = '#5e5c55';
const POSITIVE = '#1d4ed8';
const NEGATIVE = '#b42318';

/** Colors that stay apart for color-blind readers and are dark enough on the page's background. */
const PALETTE = ['#0072b2', '#d55e00', '#00805f', '#b0578f', '#3d3d3a', '#2f9bd6', '#a87900', '#7a4fb5'];

/** More lines than this make the page slow and the drawing black. */
const MAX_DRAWN = 30000;

/** Space around the drawing, and the longest that a line of length 1 is drawn. */
const MARGIN = 52;
const MAX_SCALE = 230;

/** Distance between parallel lines. */
const BOW = 22;

const SVG_NS = 'http://www.w3.org/2000/svg';

function svg(tag, attributes = {}, ...children) {
  const el = document.createElementNS(SVG_NS, tag);
  for (const [key, value] of Object.entries(attributes)) el.setAttribute(key, value);
  el.append(...children);
  return el;
}

const paletteColor = (i) =>
  i < PALETTE.length ? PALETTE[i] : `hsl(${Math.round((i * 137.5) % 360)} 60% 38%)`;

const round = (x) => Math.round(x * 100) / 100;

/** Points of the layout, scaled to fit and centered in a stage. */
function place(points, width, height) {
  const xs = points.map((p) => p[0]);
  const ys = points.map((p) => p[1]);
  const least = (list) => list.reduce((a, b) => Math.min(a, b), Infinity);
  const most = (list) => list.reduce((a, b) => Math.max(a, b), -Infinity);
  const [x0, x1, y0, y1] = [least(xs), most(xs), least(ys), most(ys)];
  const room = (size) => Math.max(40, size - 2 * MARGIN);
  const scale = Math.min(room(width) / Math.max(x1 - x0, 1e-6), room(height) / Math.max(y1 - y0, 1e-6), MAX_SCALE);
  return points.map(([x, y]) => ({
    x: width / 2 + (x - (x0 + x1) / 2) * scale,
    y: height / 2 + (y - (y0 + y1) / 2) * scale,
  }));
}

/** The control point of a line from `a` to `b` that passes `bow` beside its middle. */
function controlPoint(a, b, bow) {
  const length = Math.hypot(b.x - a.x, b.y - a.y) || 1;
  return {
    x: (a.x + b.x) / 2 - ((b.y - a.y) / length) * 2 * bow,
    y: (a.y + b.y) / 2 + ((b.x - a.x) / length) * 2 * bow,
  };
}

/** The point at `distance` from `a` towards `b`. */
function towards(a, b, distance) {
  const length = Math.hypot(b.x - a.x, b.y - a.y) || 1;
  return { x: a.x + ((b.x - a.x) / length) * distance, y: a.y + ((b.y - a.y) / length) * distance };
}

const pointOn = (a, c, b, t) => ({
  x: (1 - t) ** 2 * a.x + 2 * t * (1 - t) * c.x + t ** 2 * b.x,
  y: (1 - t) ** 2 * a.y + 2 * t * (1 - t) * c.y + t ** 2 * b.y,
});

/**
 * Lines with the same ends share one entry. Edges of a temporal graph that differ in time only are
 * one line with several times.
 */
function groupCells(structure) {
  const groups = new Map();
  structure.cells.slice(0, MAX_DRAWN).forEach((cell, index) => {
    if (cell.ends.length > 2) return;
    const key = [...cell.ends].sort((a, b) => a - b).join('-');
    if (!groups.has(key)) groups.set(key, []);
    const group = groups.get(key);
    if (structure.kind === 'temporal' && group.length > 0) group[0].labels.push(cell.label);
    else group.push({ ends: cell.ends, labels: [cell.label], index });
  });
  return [...groups.values()];
}

/** How a line looks and what it says when pointed at. */
function lineStyle(kind, line, cellName) {
  const [u, v] = line.ends;
  const label = line.labels[0];
  const name = v === undefined ? `${cellName} ${u}` : `${cellName} ${u} ${kind === 'directed' ? '→' : '–'} ${v}`;
  switch (kind) {
    case 'signed':
      return label < 0
        ? { color: NEGATIVE, dash: '6 4', title: `${name}, negative` }
        : { color: POSITIVE, title: `${name}, positive` };
    case 'weighted':
      return { color: INK, text: String(label), title: `${name}, weight ${label}` };
    case 'edge-colored':
      return { color: paletteColor(label), width: 2.2, title: `${name}, color ${label}` };
    case 'temporal':
      return { color: INK, text: line.labels.join(', '), title: `${name}, time ${line.labels.join(', ')}` };
    case 'hypergraph':
      return { color: paletteColor(line.index), width: 1.8, title: name };
    default:
      return { color: INK, title: name };
  }
}

/** Distance from a point to the line between `a` and `b`. */
function distanceToLine(p, [a, b]) {
  const [dx, dy] = [b.x - a.x, b.y - a.y];
  const t = ((p.x - a.x) * dx + (p.y - a.y) * dy) / (dx * dx + dy * dy || 1);
  const s = Math.max(0, Math.min(1, t));
  return Math.hypot(p.x - a.x - s * dx, p.y - a.y - s * dy);
}

/** With more lines than this, texts do not look out for crossings, which would take too long. */
const MAX_COMPARED = 300;

/** A place for a text on a line, away from vertices, other texts and other lines. */
function textSpot(at, taken, obstacles, others) {
  let best = null;
  for (const t of [0.5, 0.42, 0.58, 0.34, 0.66, 0.27, 0.73]) {
    const p = at(t);
    const near = (q) => Math.hypot(p.x - q.x, (p.y - q.y) * 1.3);
    const crossed = others.map((line) => distanceToLine(p, line) + 8);
    const gap = Math.min(26, ...taken.map(near), ...obstacles.map((q) => near(q) - 8), ...crossed);
    // The middle is where one expects it, so it takes a clear gain to move away.
    const score = gap - Math.abs(t - 0.5) * 12;
    if (!best || score > best.score) best = { p, score };
  }
  taken.push(best.p);
  return best.p;
}

/** Draw a structure of `wasmViewStructure` for a stage of the given size. */
function drawStructure(structure, cellName, width, height) {
  const { kind, n, cells, hubs } = structure;
  const points = place(structure.points, width, height);
  const labeled = n <= 100;
  const radius = labeled ? 11 : n <= 400 ? 5 : 3;
  const root = svg('svg', {
    xmlns: SVG_NS,
    viewBox: `0 0 ${width} ${height}`,
    role: 'img',
    'aria-label': `Drawing of a ${kind} graph with ${n} vertices and ${cells.length} ${cellName}s. Its text form is beside it.`,
    'font-family': 'ui-monospace, SFMono-Regular, Menlo, Consolas, monospace',
  });
  const lines = svg('g', { fill: 'none' });
  const texts = svg('g', { 'font-size': 11.5, 'text-anchor': 'middle', 'dominant-baseline': 'central' });
  const vertices = svg('g', { 'font-size': 10.5, 'text-anchor': 'middle', 'dominant-baseline': 'central' });
  const taken = [];
  const obstacles = points.slice(0, n);
  const center = {
    x: points.reduce((sum, p) => sum + p.x, 0) / (points.length || 1),
    y: points.reduce((sum, p) => sum + p.y, 0) / (points.length || 1),
  };

  const addLine = (d, style, end, from) => {
    const group = svg('g', {}, svg('title', {}, style.title));
    // A wide invisible line makes thin ones easy to point at.
    group.append(svg('path', { d, stroke: 'transparent', 'stroke-width': 10 }));
    const path = svg('path', { d, stroke: style.color, 'stroke-width': style.width ?? 1.5 });
    if (style.dash) path.setAttribute('stroke-dasharray', style.dash);
    group.append(path);
    if (end) {
      const angle = (Math.atan2(end.y - from.y, end.x - from.x) * 180) / Math.PI;
      group.append(svg('path', {
        d: 'M0 0L-9 -4L-7 0L-9 4Z',
        fill: style.color,
        transform: `translate(${round(end.x)} ${round(end.y)}) rotate(${round(angle)})`,
      }));
    }
    lines.append(group);
  };
  const addText = (at, text, others) => {
    const p = textSpot(at, taken, obstacles, others);
    const half = text.length * 3.5 + 3;
    // Without a background, a minus sign would be lost in its line.
    texts.append(
      svg('rect', { x: round(p.x - half), y: round(p.y - 7.5), width: 2 * half, height: 15, rx: 2, fill: '#fbfaf7' }),
      svg('text', { x: round(p.x), y: round(p.y + 0.5), fill: '#171715' }, text),
    );
  };

  const groups = groupCells(structure);
  for (const group of groups) {
    group.forEach((line, i) => {
      const style = lineStyle(kind, line, cellName);
      const a = points[line.ends[0]];
      if (line.ends.length === 1) {
        vertices.append(svg('circle', {
          cx: round(a.x), cy: round(a.y), r: radius + 4 + 3 * i, fill: 'none', stroke: style.color, 'stroke-width': 1.8,
        }, svg('title', {}, style.title)));
        return;
      }
      const b = points[line.ends[1]];
      if (line.ends[0] === line.ends[1]) {
        // Loops point away from the middle of the drawing, and further ones enclose the first.
        const out = Math.hypot(a.x - center.x, a.y - center.y) < 1 ? -Math.PI / 2 : Math.atan2(a.y - center.y, a.x - center.x);
        const size = 58 + 18 * i;
        const [p, q] = [-0.55, 0.55].map((turn) => ({
          x: a.x + size * Math.cos(out + turn), y: a.y + size * Math.sin(out + turn),
        }));
        addLine(`M${round(a.x)} ${round(a.y)}C${round(p.x)} ${round(p.y)} ${round(q.x)} ${round(q.y)} ${round(a.x)} ${round(a.y)}`, style);
        return;
      }
      // Bows are measured from the smaller end, so that opposite arcs go to different sides.
      const side = line.ends[0] < line.ends[1] ? 1 : -1;
      const bow = side * (i - (group.length - 1) / 2) * Math.min(BOW, 110 / group.length);
      const c = controlPoint(a, b, bow);
      const start = towards(a, c, radius);
      const end = towards(b, c, radius + (kind === 'directed' ? 1 : 0));
      const d = bow === 0
        ? `M${round(start.x)} ${round(start.y)}L${round(end.x)} ${round(end.y)}`
        : `M${round(start.x)} ${round(start.y)}Q${round(c.x)} ${round(c.y)} ${round(end.x)} ${round(end.y)}`;
      addLine(d, style, kind === 'directed' ? end : null, c);
      if (style.text) {
        const others = groups.length > MAX_COMPARED ? [] : groups.filter((g) => g !== group);
        addText((t) => pointOn(a, c, b, t), style.text, others.map((g) => g[0].ends.map((v) => points[v])));
      }
    });
  }

  hubs.forEach((index, i) => {
    if (index >= MAX_DRAWN) return;
    const hub = points[n + i];
    const { ends } = cells[index];
    const color = paletteColor(index);
    const group = svg('g', {}, svg('title', {}, `${cellName} {${ends.join(', ')}}`));
    for (const v of ends) {
      const from = towards(points[v], hub, radius);
      const d = `M${round(from.x)} ${round(from.y)}L${round(hub.x)} ${round(hub.y)}`;
      group.append(
        svg('path', { d, stroke: 'transparent', 'stroke-width': 10 }),
        svg('path', { d, stroke: color, 'stroke-width': 1.8 }),
      );
    }
    group.append(svg('rect', { x: round(hub.x - 4), y: round(hub.y - 4), width: 8, height: 8, rx: 1.5, fill: color }));
    lines.append(group);
  });

  for (let v = 0; v < n; v++) {
    const { x, y } = points[v];
    vertices.append(svg('circle', { cx: round(x), cy: round(y), r: radius, fill: '#ffffff', stroke: '#171715', 'stroke-width': 1.3 },
      svg('title', {}, `vertex ${v}`)));
    if (labeled) vertices.append(svg('text', { x: round(x), y: round(y + 0.5), fill: '#171715', 'pointer-events': 'none' }, String(v)));
  }
  root.append(lines, texts, vertices);
  return root;
}

/** What the lines mean, as `[sample, text]` pairs. */
function legendEntries(structure) {
  const line = (style) => svg('svg', { width: 26, height: 8, 'aria-hidden': 'true' },
    svg('path', { d: 'M1 4H25', stroke: style.color, 'stroke-width': 2.2, 'stroke-dasharray': style.dash ?? 'none' }));
  const used = [...new Set(structure.cells.map((c) => c.label))].sort((a, b) => a - b);
  switch (structure.kind) {
    case 'signed':
      return [[line({ color: POSITIVE }), 'positive'], [line({ color: NEGATIVE, dash: '6 4' }), 'negative']];
    case 'edge-colored':
      return [
        ...used.slice(0, 12).map((label) => [line({ color: paletteColor(label) }), `color ${label}`]),
        ...(used.length > 12 ? [['', `and ${used.length - 12} more; point at an edge for its color`]] : []),
      ];
    case 'weighted':
      return [['', 'Numbers are weights.']];
    case 'temporal':
      return [['', 'Numbers are the times at which an edge exists.']];
    case 'hypergraph':
      return [['', 'A square joins the vertices of one hyperedge. A ring is a hyperedge on one vertex.']];
    default:
      return [];
  }
}

/* -------------------------------------------------------------------------- */
/*  The view                                                                  */
/* -------------------------------------------------------------------------- */

/**
 * `actions` are functions of the page. Returns `{ start(), show() }`: `start` once the engine runs,
 * `show` whenever the view comes on screen.
 */
export function createKindsView({ copyText, downloadBlob, showToast }) {
  const searcher = createSearcher('kinds');
  const evaluate = createEvaluator(2);

  let kinds = [];
  let vocabulary = null;
  /** Entry of `kinds` that the form is about. */
  let kind = null;
  /** Properties and suggestions by kind. */
  const known = new Map();

  let structure = null;
  let values = {};
  let status = {};
  let analysis = null;
  let refreshTimer = null;
  let draftTimer = null;
  let ownCells = new Map();
  let simpleCells = new Map();
  let shown = false;

  function propertiesOf(id) {
    if (!known.has(id)) {
      const properties = withNames(wasmListProperties(id));
      known.set(id, {
        own: properties.filter((p) => !p.underlying),
        simple: properties.filter((p) => p.underlying),
        words: formulaWords(properties, vocabulary),
      });
    }
    return known.get(id);
  }

  /* Values */

  function analyze() {
    values = {};
    status = {};
    analysis = null;
    const { own } = propertiesOf(structure.kind);
    const names = own.map((p) => p.name);
    for (const name of names) status[name] = 'pending';
    analysis = evaluate({ structure: structure.text }, names, {
      onResult(name, outcome, value) {
        if (outcome === 'done') {
          delete status[name];
          values[name] = value;
        } else {
          status[name] = outcome;
        }
        refreshTimer ??= setTimeout(refreshValues, 40);
      },
      onUnavailable(error) {
        for (const name of Object.keys(status)) status[name] = 'failed';
        refreshValues();
        showToast(`Properties are not available: ${error}`, 3200);
      },
    });
    request(formulaNames());
    if ($('kinds-underlying').open) requestUnderlying();
  }

  function request(names) {
    const missing = names.filter((name) => !(name in values) && !(name in status));
    if (missing.length === 0 || !analysis) return;
    for (const name of missing) status[name] = 'pending';
    analysis.add(missing);
  }

  function requestUnderlying() {
    const { simple } = propertiesOf(structure.kind);
    request([...simple.filter((p) => !p.slow), ...simple.filter((p) => p.slow)].map((p) => p.name));
    refreshValues();
  }

  function fill(cell, p) {
    renderValue(cell, p.name, values[p.name], status[p.name], () => {
      status[p.name] = 'pending';
      analysis.retry(p.name);
      refreshValues();
    });
  }

  function refreshValues() {
    clearTimeout(refreshTimer);
    refreshTimer = null;
    for (const cells of [ownCells, simpleCells]) for (const [p, cell] of cells) fill(cell, p);
    updateFormulaStatus();
  }

  const listOptions = {
    fill,
    onRename: (p) => request([p.name]),
    onUse: (p) => {
      const value = values[p.name];
      if (typeof value !== 'boolean' && !Number.isFinite(value)) {
        showToast(`${p.name} has no value to use`, 2200);
        return;
      }
      const part = typeof value === 'boolean' ? (value ? p.name : `!${p.name}`) : `${p.name} == ${value}`;
      const field = $('kinds-formula');
      // The form can be about another kind than the graph shown, whose properties it does not know.
      if (kind.id !== structure.kind) selectKind(structure.kind);
      field.value = field.value.trim() ? `${field.value.trim()} && ${part}` : part;
      updateFormula();
      showToast(`Added ${part}`);
    },
    useLabel: (p) => `Add ${p.name} with this value to the formula`,
  };

  function renderLists() {
    const { own } = propertiesOf(structure.kind);
    ownCells = renderPropertyList($('kinds-own'), own, { ...listOptions, kind: structure.kind, isOpen: () => true });
    renderSimpleList();
  }

  function renderSimpleList() {
    const query = $('kinds-search').value.trim().toLowerCase();
    const list = propertiesOf(structure.kind).simple.filter((p) =>
      `${p.name} ${p.label} ${p.group} ${p.desc}`.toLowerCase().includes(query));
    simpleCells = renderPropertyList($('kinds-simple'), list, {
      ...listOptions,
      kind: structure.kind,
      isOpen: (_, index) => query !== '' || index < 1,
    });
  }

  /* Drawing */

  function draw() {
    const stage = $('kinds-stage');
    if (!structure || !shown) return;
    const { clientWidth: width, clientHeight: height } = stage;
    if (width === 0 || height === 0) return;
    stage.replaceChildren(drawStructure(structure, cellName(structure.kind), width, height));
  }

  const kindInfo = (id) => kinds.find((k) => k.id === id);
  const cellName = (id) => kindInfo(id).cell;
  const counted = (count, one, many = `${one}s`) => `${count} ${count === 1 ? one : many}`;

  function showStructure(next) {
    const sameKind = structure?.kind === next.kind;
    structure = next;
    $('kinds-text').value = next.text;
    showTextError('');
    $('kinds-title').textContent = kindInfo(next.kind).label;
    const count = next.cells.length;
    $('kinds-meta').textContent = [
      counted(next.n, 'vertex', 'vertices'),
      counted(count, cellName(next.kind)) + (count > MAX_DRAWN ? ` (${MAX_DRAWN} drawn)` : ''),
    ].join(' · ');
    $('kinds-legend').replaceChildren(...legendEntries(next).map(([sample, text]) => {
      const el = document.createElement('span');
      el.append(sample, text);
      return el;
    }));
    analyze();
    if (!sameKind) renderLists();
    refreshValues();
    draw();
  }

  function showTextError(message) {
    const el = $('kinds-text-error');
    el.textContent = message;
    el.hidden = !message;
  }

  function loadText() {
    const res = wasmViewStructure($('kinds-text').value);
    if (!res.ok) {
      showTextError(res.error);
      return;
    }
    stop();
    if (res.structure.kind !== kind.id) selectKind(res.structure.kind);
    setStatus('idle', 'Loaded from text');
    showStructure(res.structure);
  }

  /* Form */

  function formulaNames() {
    const raw = $('kinds-formula').value.trim();
    if (!raw || structure?.kind !== kind.id) return [];
    return wasmCheckFormula(kind.id, raw).properties ?? [];
  }

  function updateFormula() {
    clearTimeout(draftTimer);
    draftTimer = setTimeout(() => {
      request(formulaNames());
      updateFormulaStatus();
    }, 250);
    updateFormulaStatus();
  }

  /** Say what is wrong with the formula, or whether the graph shown satisfies it. */
  function updateFormulaStatus() {
    const el = $('kinds-formula-status');
    const raw = $('kinds-formula').value.trim();
    const set = (state, text) => {
      el.dataset.state = state;
      if (el.textContent !== text) el.textContent = text;
    };
    if (!raw) {
      set('idle', 'No formula: anything of this kind fits');
      return;
    }
    const check = wasmCheckFormula(kind.id, raw);
    if (!check.ok || check.hint) {
      set('error', check.error ?? check.hint);
      return;
    }
    if (structure?.kind !== kind.id) {
      set('idle', '');
      return;
    }
    const res = wasmEvalFormula(kind.id, raw, values, status);
    if (res.ok) set(res.value ? 'ok' : 'fail', res.value ? 'Holds for the graph shown' : 'Does not hold for the graph shown');
    else set(res.unknown ? 'idle' : 'fail', res.error);
  }

  /** Show which labels a search uses if the fields stay empty. */
  function updateLabelHints() {
    if (!kind.labels) return;
    const res = wasmDefaultLabels(kind.id, $('kinds-n').value.trim() || '0');
    $('kinds-least').placeholder = res.ok ? res.value[0] : '';
    $('kinds-most').placeholder = res.ok ? res.value[1] : '';
  }

  function selectKind(id) {
    kind = kindInfo(id);
    $('kinds-kind').value = id;
    $('kinds-desc').textContent = kind.desc;
    const word = kind.cell[0].toUpperCase() + kind.cell.slice(1);
    $('kinds-cells-label').textContent = `${word}s`;
    $('kinds-labels').hidden = !kind.labels;
    $('kinds-labels-name').textContent = kind.labels;
    $('kinds-presets').replaceChildren(
      new Option('Choose…', ''),
      ...kind.presets.map((p, i) => new Option(p.label, String(i))),
    );
    for (const field of ['kinds-cells', 'kinds-least', 'kinds-most', 'kinds-formula']) $(field).value = '';
    updateLabelHints();
    updateFormulaStatus();
  }

  function applyPreset(preset) {
    $('kinds-n').value = preset.n;
    $('kinds-cells').value = preset.cells ?? '';
    $('kinds-least').value = preset.labels?.[0] ?? '';
    $('kinds-most').value = preset.labels?.[1] ?? '';
    $('kinds-formula').value = preset.formula;
    updateLabelHints();
    updateFormula();
  }

  /* Search */

  function setStatus(state, text) {
    $('kinds-status').dataset.state = state;
    $('kinds-status-text').textContent = text;
    $('kinds-parts').replaceChildren();
  }

  function setRunning(running) {
    $('kinds-find').disabled = running;
    $('kinds-stop').disabled = !running;
  }

  function stop() {
    if (searcher.cancel()) setStatus('idle', 'Stopped. The graph shown is the one from before.');
    setRunning(false);
  }

  function showParts(parts) {
    $('kinds-parts').replaceChildren(...parts.map((part) => {
      const li = document.createElement('li');
      li.className = 'cert-item';
      li.dataset.ok = String(part.ok);
      const formula = document.createElement('span');
      formula.className = 'cert-item-label';
      formula.textContent = part.formula;
      const verdict = document.createElement('span');
      verdict.className = 'cert-item-status';
      verdict.textContent = part.ok ? 'PASS' : 'FAIL';
      const evidence = document.createElement('span');
      evidence.className = 'cert-item-evidence mono';
      evidence.textContent = part.evidence;
      li.append(formula, verdict, evidence);
      return li;
    }));
  }

  async function find() {
    if (!isWasmReady()) return;
    stop();
    const field = (id) => $(id).value;
    const req = {
      kind: kind.id,
      n: field('kinds-n'),
      cells: field('kinds-cells'),
      least: kind.labels ? field('kinds-least') : '',
      most: kind.labels ? field('kinds-most') : '',
      formula: field('kinds-formula'),
      max_iters: field('kinds-steps'),
      restarts: field('kinds-restarts'),
      seed: field('kinds-seed'),
    };
    setRunning(true);
    setStatus('running', 'Searching…');
    let outcome;
    try {
      outcome = await searcher.run(req);
    } catch (ex) {
      outcome = { res: { ok: false, error: ex instanceof Error ? ex.message : String(ex) }, elapsedMs: 0 };
    }
    if (!outcome) return; // Stopped, or replaced by a newer search.
    setRunning(false);
    const { res, elapsedMs } = outcome;
    if (!res.ok) {
      setStatus('error', res.error);
    } else if (res.refusal) {
      setStatus('unsat', `Not searched: ${res.refusal}`);
    } else {
      const steps = `${fmtNum(res.iterations)} steps (${fmtMs(elapsedMs)})`;
      setStatus(
        res.found ? 'solved' : 'unsat',
        res.found ? `Found in ${steps}` : `Not found in ${steps}. This is the closest graph; more steps or another seed may help.`,
      );
      showParts(res.parts);
      showStructure(res.structure);
    }
  }

  /* Wiring */

  function bind() {
    $('kinds-kind').addEventListener('change', (e) => {
      stop();
      selectKind(e.target.value);
      setStatus('idle', 'Idle');
      showStructure(wasmViewStructure(kind.example).structure);
    });
    $('kinds-presets').addEventListener('change', (e) => {
      if (e.target.value !== '') applyPreset(kind.presets[Number(e.target.value)]);
    });
    $('kinds-n').addEventListener('input', updateLabelHints);
    $('kinds-formula').addEventListener('input', updateFormula);
    $('kinds-formula').addEventListener('keydown', (e) => {
      if ((e.metaKey || e.ctrlKey) && e.key === 'Enter') {
        e.preventDefault();
        find();
      }
    });
    attachSuggestions($('kinds-formula'), () => propertiesOf(kind.id).words, () => true);
    $('kinds-form').addEventListener('submit', (e) => {
      e.preventDefault();
      find();
    });
    $('kinds-stop').addEventListener('click', stop);
    $('kinds-load').addEventListener('click', loadText);
    $('kinds-copy').addEventListener('click', () => structure && copyText(structure.text, 'Copied text form'));
    $('kinds-svg').addEventListener('click', () => {
      const drawing = $('kinds-stage').querySelector('svg');
      if (drawing) downloadBlob(new Blob([drawing.outerHTML], { type: 'image/svg+xml;charset=utf-8' }), `${structure.kind}-graph.svg`);
    });
    $('kinds-underlying').addEventListener('toggle', (e) => {
      if (e.target.open) requestUnderlying();
    });
    $('kinds-search').addEventListener('input', renderSimpleList);
    new ResizeObserver(draw).observe($('kinds-stage'));
  }

  /** Fill the view the first time that it is on screen with the engine running. */
  function begin() {
    if (kind || !shown || kinds.length === 0) return;
    selectKind(kinds[0].id);
    applyPreset(kind.presets[0]);
    showStructure(wasmViewStructure(kind.example).structure);
  }

  return {
    start() {
      kinds = wasmListKinds();
      vocabulary = wasmListVocabulary();
      $('kinds-kind').replaceChildren(...kinds.map((k) => new Option(k.label, k.id)));
      bind();
      begin();
    },
    show() {
      shown = true;
      begin();
      requestAnimationFrame(draw);
    },
  };
}
