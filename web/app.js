/**
 * findagraph interactive web workbench controller (Phase 2).
 * Pure ES module, zero external dependencies.
 * Connects the canvas, the charts, the families and the Kinds view. Every property value, formula
 * and search result comes from the Rust engine in `findagraph.wasm`.
 */

import {
  MAX_N,
  createGraph,
  decodeGraph6,
  degreeSequence,
  drawingData,
  encodeGraph6,
  hasEdge,
  spectralEmbedding,
  toggleEdge,
} from './engine.js';
import { createGraphCanvas } from './canvas.js';
import { renderDegreeChart, renderSpectrum } from './spectrum.js';
import {
  FAMILY_CATEGORIES,
  GRAPH_FAMILIES,
  buildFamily,
  canonicalCoords,
  getFamily,
} from './families.js';
import {
  getWasmError,
  initWasm,
  isWasmReady,
  wasmApplyConstruction,
  wasmCheckFeasibility,
  wasmCheckFormula,
  wasmEvalFormula,
  wasmListProperties,
  wasmListVocabulary,
  wasmParseQuery,
  wasmWriteQuery,
} from './wasm_bridge.js';
import { fmtMs, fmtNum, valueText } from './format.js';
import { attachSuggestions, formulaWords } from './formula_input.js';
import { createCombinationsView } from './combinations.js';
import { createKindsView } from './kinds.js';
import { SPECTRUM_JOBS, createEvaluator } from './props_client.js';
import {
  applyProperty,
  argumentFields,
  argumentsOf,
  renderPropertyList,
  renderValue,
  withNames,
} from './props_view.js';
import { createSearcher } from './synth_client.js';

const $ = (id) => document.getElementById(id);

/** Every property as in `withNames(wasmListProperties())`; empty until the engine starts. */
let properties = [];

/** The entries of `properties` by id. */
let propertyMap = new Map();

/** What formulas can contain besides properties, from the engine. */
let vocabulary = null;

/** `formulaWords` for the suggestions, or null until the engine starts. */
let words = null;

const evaluate = createEvaluator();
const searcher = createSearcher('simple');

/** How long the page waits for new values before it shows placeholders, or partial results. */
const REFRESH_MS = 100;

/** The longest that quick edits in a row can put that off. */
const MAX_OUTDATED_MS = 300;

/** Longest graph6 string that is put in the page's address or shown in full. */
const MAX_LINK_GRAPH6 = 100000;

const state = {
  /** The query that the controls stand for, and what is wrong with the one in the field. */
  query: null,
  queryError: null,
  graph: null,
  drawing: null,            // drawingData() of the graph
  allProps: {},             // values for the current graph only, by name with arguments
  draftProps: [],           // names that the formula being typed and the picker ask for
  draftTimer: null,
  propStatus: {},           // job -> 'pending' | 'slow' | 'failed', for values not in allProps
  spectra: {},              // job -> eigenvalues
  analysis: null,           // background evaluation of the current graph
  analysisRefresh: null,    // timer that batches updates of the panels
  outdatedSince: null,      // when the panels began to show values of an earlier graph
  name: 'Petersen',
  sourceId: 'petersen',
  layout: 'canonical',
  editMode: false,
  overlays: {
    labels: true,
    bridges: false,
    bipartite: false,
    showGrid: true,
    nodeSize: 'uniform',
    nodeColor: 'plain',
    edgeStyle: 'hairline',
  },
  spectrumMode: 'adjacency',
  activeTab: 'properties',
  activeView: 'synthesize',
  selectedVertex: null,
  activeFormulas: [],       // { uid, src, properties }
  activePropConstraints: [], // { uid, propId, label, kind, op, target }, propId with arguments
  familyCategory: 'all',
  proofsModule: 'all',
  uidCounter: 1,
  toastTimer: null,
};

let canvasCtrl = null;
let kindsView = null;
let combinationsView = null;

/** Value cells of the rendered property rows, by property. */
let propCells = new Map();

function showToast(message, durationMs = 2000) {
  const el = $('toast');
  if (!el) return;
  el.textContent = message;
  el.hidden = false;
  if (state.toastTimer) clearTimeout(state.toastTimer);
  state.toastTimer = setTimeout(() => {
    el.hidden = true;
    state.toastTimer = null;
  }, durationMs);
}

function fmtEig(val) {
  if (!Number.isFinite(val)) return '—';
  const cleaned = Math.abs(val) < 1e-10 ? 0 : val;
  return cleaned.toFixed(4).replace(/(\.\d{2,}?)0+$/, '$1');
}

function downloadBlob(blob, filename) {
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url;
  a.download = filename;
  document.body.appendChild(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

function slugName(name) {
  return (name || 'graph')
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, '-')
    .replace(/^-|-$/g, '') || 'graph';
}

function buildPermalink(g6) {
  const url = new URL(window.location.href);
  url.hash = `g6=${encodeURIComponent(g6)}`;
  return url.toString();
}

function syncUrlHash(g6) {
  if (!g6) return;
  if (g6.length > MAX_LINK_GRAPH6) {
    history.replaceState(null, '', window.location.pathname + window.location.search);
    return;
  }
  const nextHash = `#g6=${encodeURIComponent(g6)}`;
  if (window.location.hash !== nextHash) {
    history.replaceState(null, '', nextHash);
  }
}

function copyPermalink(g6) {
  if (g6.length > MAX_LINK_GRAPH6) {
    showToast('This graph is too large for a link. Copy its graph6 instead.', 3200);
    return;
  }
  syncUrlHash(g6);
  copyText(buildPermalink(g6), 'Copied permalink');
}

async function copyText(text, label = 'Copied') {
  try {
    await navigator.clipboard.writeText(text);
    showToast(label);
  } catch {
    const ta = document.createElement('textarea');
    ta.value = text;
    ta.style.position = 'fixed';
    ta.style.opacity = '0';
    document.body.appendChild(ta);
    ta.select();
    try {
      document.execCommand('copy');
      showToast(label);
    } catch {
      showToast('Copy failed', 2500);
    }
    ta.remove();
  }
}

/** Property that each option of the base constraints is checked against. */
const BASE_CONSTRAINT_PROPS = {
  n: ['order'],
  regular: ['is_regular', 'min_degree', 'max_degree'],
  edges: ['size'],
  connected: ['is_connected', 'num_components'],
  bridgeless: ['is_bridgeless', 'num_bridges'],
  triangle_free: ['num_triangles'],
  bipartite: ['is_bipartite'],
  girth_min: ['girth'],
  diameter_max: ['diameter'],
  diameter_eq: ['diameter'],
  min_deg: ['min_degree'],
  max_deg: ['max_degree'],
};

/** Inputs by the key that a query uses for them. A checkbox turns the optional ones on. */
const NUMBER_CONTROLS = {
  n: 'c-n',
  girth_min: 'c-girth-min',
  diameter_max: 'c-diam-max',
  diameter_eq: 'c-diam-eq',
  min_deg: 'c-min-deg',
  max_deg: 'c-max-deg',
};
const FLAG_CONTROLS = {
  connected: 'c-connected',
  bridgeless: 'c-bridgeless',
  triangle_free: 'c-triangle-free',
  bipartite: 'c-bipartite',
};
const OPTIONAL_CONTROLS = { regular: ['c-regular', 'c-k'], m: ['c-use-edges', 'c-edges'] };
const SETTING_CONTROLS = {
  max_iters: ['c-max-steps', 'solver-budget'],
  restarts: ['solver-restarts'],
  seed: ['solver-seed'],
};

const NO_ORDER = 'Add the number of vertices, such as n=10';

/** Properties that the certificate depends on. */
function certificateProps() {
  return new Set([
    ...Object.keys(readConstraintsFromForm()).flatMap((key) => BASE_CONSTRAINT_PROPS[key] ?? []),
    ...state.activeFormulas.flatMap((f) => f.properties),
    ...state.activePropConstraints.map((c) => c.propId),
  ]);
}

/** Every value to compute, starting with what is on display and ending with the slowest. */
function analysisJobs() {
  return [
    ...new Set([
      ...certificateProps(),
      ...state.draftProps,
      ...properties.filter((p) => !p.slow).map((p) => p.name),
      ...Object.values(SPECTRUM_JOBS),
      ...properties.map((p) => p.name),
    ]),
  ];
}

/** Compute values that are not on the list yet, such as those with other arguments. */
function requestValues(names) {
  const missing = names.filter((name) => !(name in state.allProps) && !(name in state.propStatus));
  if (missing.length === 0 || !state.analysis) return;
  for (const name of missing) state.propStatus[name] = 'pending';
  state.analysis.add(missing);
}

/** `requestValues` for names that change while typing, after a short pause. */
function requestDraftValues(names) {
  state.draftProps = names;
  clearTimeout(state.draftTimer);
  state.draftTimer = setTimeout(() => {
    requestValues(names);
    updateFormulaStatus();
  }, 250);
}

/**
 * Compute what the panels show about the current graph. The old values are dropped at once, but
 * the panels other than the certificate keep showing them until the new ones arrive or a short
 * time has passed: that avoids flicker while editing small graphs.
 */
function analyzeGraph() {
  state.allProps = {};
  state.spectra = {};
  state.propStatus = {};
  state.analysis = null;
  const now = performance.now();
  state.outdatedSince ??= now;
  clearTimeout(state.analysisRefresh);
  state.analysisRefresh = setTimeout(
    refreshAnalysis,
    Math.min(REFRESH_MS, state.outdatedSince + MAX_OUTDATED_MS - now),
  );
  if (!isWasmReady()) return;
  $('engine-error').hidden = true;

  const jobs = analysisJobs();
  for (const job of jobs) state.propStatus[job] = 'pending';
  const forCertificate = certificateProps();

  state.analysis = evaluate({ graph6: state.drawing.graph6 }, jobs, {
    onResult(job, status, value) {
      if (status !== 'done') {
        state.propStatus[job] = status;
      } else {
        delete state.propStatus[job];
        if (Array.isArray(value)) state.spectra[job] = value;
        else state.allProps[job] = value;
      }
      if (!Object.values(state.propStatus).includes('pending')) {
        refreshAnalysis();
        return;
      }
      state.analysisRefresh ??= setTimeout(refreshAnalysis, REFRESH_MS);
      if (forCertificate.delete(job) && forCertificate.size === 0) refreshCertificate();
    },
    onUnavailable: showEngineError,
  });
}

/** Show the values that have arrived since the last refresh. */
function refreshAnalysis() {
  clearTimeout(state.analysisRefresh);
  state.analysisRefresh = null;
  state.outdatedSince = null;
  renderSummary();
  for (const [p, cell] of propCells) fillPropCell(cell, p);
  refreshCertificate();
  syncPropConstraintValue();
  if (state.activeTab === 'spectrum') renderActiveCharts();
}

/** Update the certificate, unless that would interrupt the editing of a constraint. */
function refreshCertificate() {
  const editing = document.activeElement?.closest('#active-formulas-list, #active-constraints-list');
  if (!editing) updateCertificatePanel();
}

/** Text for a property of the current graph: its value, or a placeholder while there is none. */
function propText(id, digits) {
  const val = state.allProps[id];
  // The diameter of a disconnected graph is undefined as a property.
  return valueText(id === 'diameter' && val === null ? Infinity : val, state.propStatus[id], digits);
}

/** Evaluate a formula with the values known so far. `unknown` is set if it may still change. */
function evalFormula(src) {
  if (!isWasmReady()) return { ok: false, unknown: true, error: engineMissingMessage() };
  return wasmEvalFormula('simple', src, state.allProps, state.propStatus);
}

/** Whether a condition holds, or null while that is unknown. */
function holds(src) {
  const ev = evalFormula(src);
  if (ev.ok) return ev.value === true;
  return ev.unknown ? null : false;
}

function retryProperty(job) {
  if (!state.analysis) return;
  state.propStatus[job] = 'pending';
  state.analysis.retry(job);
  refreshAnalysis();
}

/* -------------------------------------------------------------------------- */
/*  Dialog & View Controls                                                    */
/* -------------------------------------------------------------------------- */

function openDialog(id) {
  const dlg = $(id);
  if (!dlg) return;
  if (id === 'dialog-graph6') {
    prepareGraph6Dialog();
  }
  if (!dlg.open) {
    dlg.showModal();
  }
}

function setupDialogs() {
  if (!('commandForElement' in HTMLButtonElement.prototype)) {
    document.querySelectorAll('button[command="show-modal"][commandfor]').forEach((btn) => {
      btn.addEventListener('click', () => {
        const targetId = btn.getAttribute('commandfor');
        if (targetId) openDialog(targetId);
      });
    });
  } else {
    $('btn-graph6')?.addEventListener('click', () => prepareGraph6Dialog());
  }

  if (!('closedBy' in HTMLDialogElement.prototype)) {
    const outside = (e, dialog) => {
      const r = dialog.getBoundingClientRect();
      return e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom;
    };
    document.querySelectorAll('dialog[closedby="any"]').forEach((dialog) => {
      let pressedOutside = false;
      dialog.addEventListener('pointerdown', (e) => {
        pressedOutside = outside(e, dialog);
      });
      dialog.addEventListener('pointerup', (e) => {
        if (pressedOutside && outside(e, dialog)) dialog.close();
      });
    });
  }

  document.querySelectorAll('dialog').forEach((dialog) => {
    dialog.addEventListener('close', () => {
      dialog.returnValue = '';
    });
  });

  $('btn-g6-load')?.addEventListener('click', handleGraph6Load);
  $('g6-input')?.addEventListener('keydown', (e) => {
    if ((e.metaKey || e.ctrlKey) && e.key === 'Enter') {
      e.preventDefault();
      handleGraph6Load();
    }
  });
  $('btn-g6-copy')?.addEventListener('click', () => {
    const g6 = state.drawing?.graph6 || encodeGraph6(state.graph);
    copyText(g6, 'Copied graph6');
  });
  $('btn-g6-permalink')?.addEventListener('click', () => {
    const g6 = state.drawing?.graph6 || encodeGraph6(state.graph);
    copyPermalink(g6);
  });
  $('btn-dialog-svg')?.addEventListener('click', exportSVGFile);
  $('btn-dialog-png')?.addEventListener('click', exportPNGFile);
}

function prepareGraph6Dialog() {
  const input = $('g6-input');
  const err = $('g6-error');
  if (input && state.drawing) {
    const g6 = state.drawing.graph6;
    input.value = g6.length > MAX_LINK_GRAPH6 ? '' : g6;
  }
  if (err) {
    err.textContent = '';
    err.hidden = true;
  }
}

function handleGraph6Load() {
  const input = $('g6-input');
  const err = $('g6-error');
  const raw = (input?.value || '').trim();
  if (!raw) {
    if (err) {
      err.textContent = 'Enter a valid graph6 string.';
      err.hidden = false;
    }
    return;
  }
  try {
    const g = decodeGraph6(raw);
    if (err) {
      err.textContent = '';
      err.hidden = true;
    }
    stopSynthesizer();
    setGraph(g, { name: `graph6 (n=${g.n})`, sourceId: '', relayout: true, layout: 'auto', updateHash: true });
    $('dialog-graph6')?.close();
    showToast(`Loaded graph6 (n=${g.n})`);
  } catch (ex) {
    if (err) {
      err.textContent = ex instanceof Error ? ex.message : String(ex);
      err.hidden = false;
    }
  }
}

function setView(view) {
  const valid = ['synthesize', 'inspect', 'kinds', 'families', 'combinations', 'proofs'].includes(view) ? view : 'synthesize';
  state.activeView = valid;
  document.body.dataset.view = valid;

  document.querySelectorAll('[data-view-btn]').forEach((btn) => {
    const isCurrent = btn.getAttribute('data-view-btn') === valid;
    if (isCurrent) {
      btn.setAttribute('aria-current', 'page');
    } else {
      btn.removeAttribute('aria-current');
    }
  });

  const workbench = $('view-workbench');
  const families = $('view-families');
  const proofs = $('view-proofs');
  if (workbench) workbench.hidden = valid !== 'synthesize' && valid !== 'inspect';
  $('view-kinds').hidden = valid !== 'kinds';
  if (valid === 'kinds') kindsView.show();
  $('view-combinations').hidden = valid !== 'combinations';
  if (valid === 'combinations') combinationsView.show();
  if (families) families.hidden = valid !== 'families';
  if (proofs) proofs.hidden = valid !== 'proofs';

  if (valid === 'synthesize' || valid === 'inspect') {
    requestAnimationFrame(() => {
      canvasCtrl?.resize();
      if (state.activeTab === 'spectrum' || state.activeTab === 'degree') {
        renderActiveCharts();
      }
    });
  }
}

function setInspectorTab(tabId) {
  const valid = ['properties', 'spectrum', 'degree', 'data'].includes(tabId)
    ? tabId
    : 'properties';
  state.activeTab = valid;

  document.querySelectorAll('[data-tab]').forEach((btn) => {
    const active = btn.getAttribute('data-tab') === valid;
    btn.setAttribute('aria-selected', active ? 'true' : 'false');
    btn.tabIndex = active ? 0 : -1;
    const panel = $(`tabpanel-${btn.getAttribute('data-tab')}`);
    if (panel) panel.hidden = !active;
  });

  if (valid === 'spectrum' || valid === 'degree') {
    requestAnimationFrame(() => renderActiveCharts());
  }
}

/* -------------------------------------------------------------------------- */
/*  Formula & Property Constraint Builders                                    */
/* -------------------------------------------------------------------------- */

function populateFormulaPresets() {
  const sel = $('formula-presets');
  if (!sel) return;
  sel.replaceChildren();
  const placeholder = document.createElement('option');
  placeholder.value = '';
  placeholder.textContent = 'Presets…';
  sel.appendChild(placeholder);

  for (const p of vocabulary.presets) {
    const opt = document.createElement('option');
    opt.value = p.formula;
    opt.textContent = p.label;
    opt.title = p.desc;
    sel.appendChild(opt);
  }
}

/** Fill the lists of constructions of the current graph. */
function populateConstructions() {
  const options = () => vocabulary.constructions.map((c) => {
    const opt = new Option(`${c.name}(G)`, c.name);
    opt.title = c.desc;
    return opt;
  });
  $('construction-select')?.replaceChildren(...options());
  $('prop-constraint-of')?.replaceChildren(new Option('G', ''), ...options());
  updateConstructionHint();
}

function updateConstructionHint() {
  const chosen = vocabulary?.constructions.find((c) => c.name === $('construction-select')?.value);
  const hint = $('construction-hint');
  if (hint) hint.textContent = chosen ? `${chosen.name}(G): ${chosen.desc}.` : '';
}

/** Replace the current graph by a construction of it. */
function applyConstruction() {
  const name = $('construction-select')?.value;
  if (!state.graph || !name) return;
  const res = wasmApplyConstruction(name, state.drawing.graph6);
  if (!res.ok) {
    showToast(res.error, 3200);
    return;
  }
  stopSynthesizer();
  const g = decodeGraph6(res.graph6);
  // The complement and the square keep the vertices.
  const sameVertices = name === 'complement' || name === 'square';
  setGraph(g, {
    name: `${name}(${state.name})`,
    sourceId: '',
    preservePositions: sameVertices,
    relayout: !sameVertices,
    layout: sameVertices ? undefined : 'auto',
    updateHash: true,
  });
  if (!sameVertices) setLayoutButtonState('auto');
}

function checkFormula(src) {
  return isWasmReady() ? wasmCheckFormula('simple', src) : { ok: false, error: engineMissingMessage() };
}

/** Like `checkFormula`, for a formula used as a constraint: a bare number is an error. */
function checkConstraintFormula(src) {
  const check = checkFormula(src);
  return check.ok && check.hint ? { ok: false, error: check.hint } : check;
}

/** Ask for the values that the formula being typed and the picked property need. */
function updateDrafts() {
  const raw = $('formula-input')?.value.trim();
  const picked = pickedProperty();
  requestDraftValues([
    ...((raw && checkFormula(raw).properties) || []),
    ...(picked?.ok ? [picked.name] : []),
  ]);
}

function updateFormulaStatus() {
  const input = $('formula-input');
  const status = $('formula-status');
  if (!input || !status) return;
  const raw = input.value.trim();
  if (!raw) {
    status.dataset.state = 'idle';
    status.textContent = 'No formula';
    return;
  }
  const ev = evalFormula(raw);
  if (!ev.ok) {
    status.dataset.state = ev.unknown ? 'idle' : 'error';
    status.textContent = ev.error;
    return;
  }
  if (ev.type === 'bool') {
    status.dataset.state = ev.value ? 'ok' : 'fail';
    status.textContent = ev.value ? 'PASS (penalty 0)' : `FAIL (penalty ${fmtNum(ev.penalty, 3)})`;
  } else {
    status.dataset.state = 'ok';
    status.textContent = `= ${fmtNum(ev.value, 4)}`;
  }
}

function addActiveFormula() {
  const input = $('formula-input');
  const raw = (input?.value || '').trim();
  if (!raw) return;
  const parsed = checkConstraintFormula(raw);
  if (!parsed.ok) {
    updateFormulaStatus();
    showToast(parsed.error || 'Invalid formula', 2600);
    return;
  }
  state.activeFormulas.push({
    uid: state.uidCounter++,
    src: raw,
    properties: parsed.properties,
  });
  requestValues(parsed.properties);
  if (input) input.value = '';
  updateFormulaStatus();
  renderActiveFormulaPills();
  constraintsChanged();
}

function renderActiveFormulaPills() {
  const list = $('active-formulas-list');
  if (!list) return;
  list.replaceChildren();
  for (const f of state.activeFormulas) {
    const ok = holds(f.src);
    const pill = document.createElement('div');
    pill.className = 'active-pill active-pill-editable';
    pill.dataset.ok = okLabel(ok, 'true', 'false', 'unknown');

    if (f.editing) {
      const inp = document.createElement('input');
      inp.type = 'text';
      inp.className = 'pill-formula-input';
      inp.value = f.src;
      inp.spellcheck = false;
      inp.setAttribute('aria-label', 'Edit formula constraint');

      const commit = () => {
        const nextSrc = inp.value.trim();
        if (!nextSrc) {
          f.editing = false;
          renderActiveFormulaPills();
          return;
        }
        const parsed = checkConstraintFormula(nextSrc);
        if (!parsed.ok) {
          showToast(parsed.error || 'Invalid formula', 2400);
          inp.focus();
          return;
        }
        f.src = nextSrc;
        f.properties = parsed.properties;
        requestValues(parsed.properties);
        f.editing = false;
        renderActiveFormulaPills();
        constraintsChanged();
      };

      inp.addEventListener('keydown', (e) => {
        if (e.key === 'Enter') {
          e.preventDefault();
          commit();
        } else if (e.key === 'Escape') {
          e.preventDefault();
          f.editing = false;
          renderActiveFormulaPills();
        }
      });
      inp.addEventListener('blur', commit);
      pill.appendChild(inp);
      list.appendChild(pill);
      requestAnimationFrame(() => inp.focus());
      continue;
    }

    const head = document.createElement('div');
    head.className = 'pill-head-row';

    const txt = document.createElement('span');
    txt.className = 'active-pill-text';
    txt.textContent = f.src;
    txt.title = 'Click to edit formula';
    txt.style.cursor = 'text';
    txt.addEventListener('click', () => {
      f.editing = true;
      renderActiveFormulaPills();
    });

    const controls = document.createElement('span');
    controls.className = 'active-pill-meta';

    const badge = document.createElement('span');
    badge.className = 'active-pill-badge';
    badge.textContent = okLabel(ok, 'PASS', 'FAIL', '?');
    if (ok !== true) badge.title = evalFormula(f.src).error ?? '';

    const editBtn = document.createElement('button');
    editBtn.type = 'button';
    editBtn.className = 'pill-edit-btn';
    editBtn.setAttribute('aria-label', `Edit formula ${f.src}`);
    editBtn.textContent = 'Edit';
    editBtn.addEventListener('click', () => {
      f.editing = true;
      renderActiveFormulaPills();
    });

    const rm = document.createElement('button');
    rm.type = 'button';
    rm.className = 'pill-remove';
    rm.setAttribute('aria-label', `Remove formula ${f.src}`);
    rm.textContent = '×';
    rm.addEventListener('click', () => {
      state.activeFormulas = state.activeFormulas.filter((item) => item.uid !== f.uid);
      renderActiveFormulaPills();
      constraintsChanged();
    });

    controls.append(badge, editBtn, rm);
    head.append(txt, controls);
    pill.appendChild(head);
    list.appendChild(pill);
  }
}

/** List the groups of properties, with their sizes, in the two filters. */
function populatePropGroups() {
  const sizes = new Map();
  for (const p of properties) sizes.set(p.group, (sizes.get(p.group) ?? 0) + 1);
  for (const id of ['prop-constraint-cat', 'props-cat-filter']) {
    const sel = $(id);
    if (!sel) continue;
    sel.options[0].textContent = `All (${properties.length})`;
    sel.append(...[...sizes].map(([group, size]) => new Option(`${group} (${size})`, group)));
  }
}

/** Whether a property is in the chosen group and matches the search text. */
function matchesFilter(p, group, query) {
  if (group !== 'all' && p.group !== group) return false;
  return !query || `${p.name} ${p.label} ${p.group} ${p.desc}`.toLowerCase().includes(query);
}

function populatePropConstraintPicker() {
  const group = $('prop-constraint-cat')?.value || 'all';
  const query = ($('prop-constraint-search')?.value || '').trim().toLowerCase();
  const picker = $('prop-constraint-picker');
  if (!picker) return;

  const prev = picker.value;
  const filtered = properties.filter((p) => matchesFilter(p, group, query));
  picker.replaceChildren(...filtered.map((p) => new Option(`${p.label} (${p.base})`, p.id)));
  if (filtered.some((p) => p.id === prev)) picker.value = prev;
  if (picker.value !== prev || !picker.dataset.shown) renderPickerArguments();
  syncPropConstraintOpUI();
}

/** Arguments chosen for the property in the picker. */
let pickerArguments = [];

/** Show fields for what the picked property takes in parentheses. */
function renderPickerArguments() {
  const picker = $('prop-constraint-picker');
  const box = $('prop-constraint-args');
  const p = propertyMap.get(picker?.value);
  if (!box) return;
  picker.dataset.shown = p?.id ?? '';
  pickerArguments = p ? argumentsOf(p) : [];
  box.hidden = !p?.args.length;
  if (box.hidden) return;
  box.replaceChildren(
    argumentFields(p, pickerArguments, (values) => {
      const res = applyProperty('simple', p, values, $('prop-constraint-of')?.value);
      if (!res.ok) return res.error;
      pickerArguments = values;
      updateDrafts();
      syncPropConstraintValue();
      return null;
    }),
  );
}

/** The picked property with its arguments and construction: `{ ok, name, error }`. */
function pickedProperty() {
  const p = propertyMap.get($('prop-constraint-picker')?.value);
  return p && applyProperty('simple', p, pickerArguments, $('prop-constraint-of')?.value);
}

function syncPropConstraintOpUI() {
  const picker = $('prop-constraint-picker');
  const opSel = $('prop-constraint-op');
  const valInput = $('prop-constraint-val');
  if (!picker || !opSel || !valInput) return;

  const meta = propertyMap.get(picker.value);
  if (!meta) return;
  const isBool = meta.kind === 'bool';
  const prevOp = opSel.value;
  const ops = isBool
    ? [['true', 'true'], ['false', 'false']]
    : [['==', '=='], ['!=', '!='], ['<', '<'], ['<=', '<='], ['>', '>'], ['>=', '>=']];

  const needsRebuild = opSel.options.length !== ops.length ||
    ops.some(([v], i) => opSel.options[i]?.value !== v);
  if (needsRebuild) {
    opSel.replaceChildren();
    for (const [val, label] of ops) {
      const opt = document.createElement('option');
      opt.value = val;
      opt.textContent = label;
      opSel.appendChild(opt);
    }
  }

  if (ops.some(([v]) => v === prevOp)) {
    opSel.value = prevOp;
  } else {
    opSel.value = isBool ? 'true' : '==';
  }

  if (isBool) {
    valInput.disabled = true;
    valInput.value = '';
    valInput.placeholder = '—';
  } else {
    valInput.disabled = false;
    valInput.placeholder = 'val';
  }
  syncPropConstraintValue();
}

/** Offer the current value of the picked property, once for each property. */
function syncPropConstraintValue() {
  const valInput = $('prop-constraint-val');
  if (!valInput || valInput.disabled || document.activeElement === valInput) return;
  const name = pickedProperty()?.name;
  const current = state.allProps[name];
  if (valInput.dataset.propId === name && valInput.value !== '') return;
  const usable = typeof current === 'number' && Number.isFinite(current);
  valInput.value = usable ? fmtNum(current, 2) : '';
  valInput.dataset.propId = usable ? name : '';
}

function evalPropConstraint(c) {
  return { ok: holds(propConstraintToFormula(c)), actual: propText(c.propId, 3) };
}

/** Add the constraint in the picker, or that `property` keeps its current value. */
function addActivePropConstraint(property = null) {
  const meta = property ?? propertyMap.get($('prop-constraint-picker')?.value);
  if (!meta) return;
  const picked = property ? { ok: true, name: property.name } : pickedProperty();
  if (!picked.ok) {
    showToast(picked.error, 2600);
    return;
  }
  const current = state.allProps[picked.name];
  const isBool = meta.kind === 'bool';
  if (property && typeof current !== (isBool ? 'boolean' : 'number')) {
    showToast(`${picked.name} has no value to use`, 2200);
    return;
  }

  const op = property ? (isBool ? String(current) : '==') : $('prop-constraint-op')?.value;
  let target;
  if (!isBool) {
    const raw = property ? current : $('prop-constraint-val')?.value.trim();
    target = Number(raw);
    if (raw === '' || !Number.isFinite(target)) {
      showToast('Enter a numeric threshold value', 2200);
      return;
    }
  }

  state.activePropConstraints.push({
    uid: state.uidCounter++,
    propId: picked.name,
    label: meta.label,
    kind: meta.kind,
    op,
    target,
  });
  requestValues([picked.name]);
  renderActivePropConstraintPills();
  constraintsChanged();
  if (property) showToast(`Constrained ${picked.name}`);
}

/** Pick a label for a check, whose `ok` is null while the outcome is unknown. */
function okLabel(ok, pass, fail, unknown) {
  return ok === null ? unknown : ok ? pass : fail;
}

function renderActivePropConstraintPills() {
  const list = $('active-constraints-list');
  if (!list) return;
  list.replaceChildren();
  for (const c of state.activePropConstraints) {
    const res = evalPropConstraint(c);
    const pill = document.createElement('div');
    pill.className = 'active-pill active-pill-editable';
    pill.dataset.ok = okLabel(res.ok, 'true', 'false', 'unknown');

    const head = document.createElement('div');
    head.className = 'pill-head-row';

    const txt = document.createElement('span');
    txt.className = 'active-pill-text mono';
    txt.textContent = c.propId;
    txt.title = `${c.label} (${c.propId})`;

    const right = document.createElement('span');
    right.className = 'active-pill-meta';

    const badge = document.createElement('span');
    badge.className = 'active-pill-badge';
    badge.textContent = okLabel(res.ok, 'PASS', 'FAIL', '?');

    const rm = document.createElement('button');
    rm.type = 'button';
    rm.className = 'pill-remove';
    rm.setAttribute('aria-label', `Remove constraint ${c.propId}`);
    rm.textContent = '×';
    rm.addEventListener('click', () => {
      state.activePropConstraints = state.activePropConstraints.filter((item) => item.uid !== c.uid);
      renderActivePropConstraintPills();
      constraintsChanged();
    });

    right.append(badge, rm);
    head.append(txt, right);

    const editRow = document.createElement('div');
    editRow.className = 'pill-edit-row';

    const opSel = document.createElement('select');
    opSel.className = 'pill-op-select';
    opSel.setAttribute('aria-label', `Operator for ${c.propId}`);
    const ops = c.kind === 'bool'
      ? [['true', '== true'], ['false', '== false']]
      : [['==', '=='], ['!=', '!='], ['<', '<'], ['<=', '<='], ['>', '>'], ['>=', '>=']];
    for (const [val, label] of ops) {
      const opt = document.createElement('option');
      opt.value = val;
      opt.textContent = label;
      if (val === c.op) opt.selected = true;
      opSel.appendChild(opt);
    }
    opSel.addEventListener('change', () => {
      c.op = opSel.value;
      renderActivePropConstraintPills();
      constraintsChanged();
    });
    editRow.appendChild(opSel);

    if (c.kind !== 'bool') {
      const valInp = document.createElement('input');
      valInp.type = 'text';
      valInp.className = 'pill-val-input tabular';
      valInp.value = fmtNum(c.target, 4);
      valInp.setAttribute('aria-label', `Target value for ${c.propId}`);
      const commitVal = () => {
        const next = Number(valInp.value.trim());
        if (!Number.isFinite(next)) {
          valInp.value = fmtNum(c.target, 4);
          return;
        }
        c.target = next;
        renderActivePropConstraintPills();
        constraintsChanged();
      };
      valInp.addEventListener('change', commitVal);
      valInp.addEventListener('keydown', (e) => {
        if (e.key === 'Enter') {
          e.preventDefault();
          commitVal();
        }
      });
      editRow.appendChild(valInp);
    }

    const actualSpan = document.createElement('span');
    actualSpan.className = 'active-pill-meta mono tabular';
    actualSpan.textContent = `now ${res.actual}`;
    editRow.appendChild(actualSpan);

    pill.append(head, editRow);
    list.appendChild(pill);
  }
}

/* -------------------------------------------------------------------------- */
/*  Constraint Reading & Synthesis                                            */
/* -------------------------------------------------------------------------- */

function readOptionalInt(id) {
  const el = $(id);
  if (!el) return undefined;
  const raw = el.value.trim();
  if (raw === '') return undefined;
  const n = Number(raw);
  return Number.isFinite(n) ? Math.trunc(n) : undefined;
}

function readConstraintsFromForm() {
  const spec = {};
  const n = readOptionalInt('c-n');
  if (n !== undefined) spec.n = n;

  if ($('c-regular')?.checked) {
    const k = readOptionalInt('c-k');
    spec.regular = true;
    if (k !== undefined) spec.k = k;
  }

  if ($('c-use-edges')?.checked) {
    const m = readOptionalInt('c-edges');
    if (m !== undefined) spec.edges = m;
  }

  if ($('c-connected')?.checked) spec.connected = true;
  if ($('c-bridgeless')?.checked) spec.bridgeless = true;
  if ($('c-triangle-free')?.checked) spec.triangle_free = true;
  if ($('c-bipartite')?.checked) spec.bipartite = true;

  const girthMin = readOptionalInt('c-girth-min');
  if (girthMin !== undefined) spec.girth_min = girthMin;
  const diamMax = readOptionalInt('c-diam-max');
  if (diamMax !== undefined) spec.diameter_max = diamMax;
  const diamEq = readOptionalInt('c-diam-eq');
  if (diamEq !== undefined) spec.diameter_eq = diamEq;
  const minDeg = readOptionalInt('c-min-deg');
  if (minDeg !== undefined) spec.min_deg = minDeg;
  const maxDeg = readOptionalInt('c-max-deg');
  if (maxDeg !== undefined) spec.max_deg = maxDeg;

  return spec;
}

function readSolverSettings() {
  return {
    budget: Math.max(100, readOptionalInt('solver-budget') || readOptionalInt('c-max-steps') || 6000),
    restarts: Math.max(1, readOptionalInt('solver-restarts') || 1),
    seed: readOptionalInt('solver-seed') ?? 42,
  };
}

function setSynthStatus(stateKey, text, iter = 0, energy = null, best = null) {
  const box = $('synth-status');
  if (box) box.dataset.state = stateKey;
  const txt = $('synth-status-text');
  if (txt) txt.textContent = text;
  const iterEl = $('synth-iter');
  if (iterEl) iterEl.textContent = String(iter);
  const enEl = $('synth-energy');
  if (enEl) enEl.textContent = energy === null ? '—' : fmtNum(energy, 3);
  const bestEl = $('synth-best');
  if (bestEl) bestEl.textContent = best === null ? '—' : fmtNum(best, 3);
}

function stopSynthesizer() {
  if (searcher.cancel()) {
    // The WASM solver reports nothing until it finishes, so the current graph stays.
    setSynthStatus('idle', 'Stopped', 0, null, null);
  }
  const runBtn = $('btn-synth-run');
  const stopBtn = $('btn-synth-stop');
  if (runBtn) runBtn.disabled = false;
  if (stopBtn) stopBtn.disabled = true;
}

function propConstraintToFormula(c) {
  if (c.kind === 'bool') {
    return c.op === 'false' ? `!${c.propId}` : c.propId;
  }
  return `${c.propId} ${c.op} ${c.target}`;
}

function tooLargeMessage(n) {
  return `n=${n} is too large: graphs are limited to ${MAX_N} vertices`;
}

function updateBaseConstraintHint() {
  const el = $('base-constraint-hint');
  if (!el) return;
  const n = readOptionalInt('c-n');
  const useReg = Boolean($('c-regular')?.checked);
  const k = readOptionalInt('c-k');
  const useEdges = Boolean($('c-use-edges')?.checked);
  const m = readOptionalInt('c-edges');

  el.dataset.warn = 'false';
  if (n === undefined || n < 2) {
    el.textContent = 'Enter n ≥ 2';
    el.dataset.warn = 'true';
    return;
  }
  if (n > MAX_N) {
    el.textContent = tooLargeMessage(n);
    el.dataset.warn = 'true';
    return;
  }
  if (useReg && k !== undefined) {
    if (k >= n) {
      el.textContent = `Infeasible: k=${k} must be < n=${n}`;
      el.dataset.warn = 'true';
    } else if ((n * k) % 2 !== 0) {
      el.textContent = `Infeasible: n·k = ${n * k} is odd`;
      el.dataset.warn = 'true';
    } else {
      el.textContent = `Regular implies m = ${(n * k) / 2} edges`;
    }
    return;
  }
  if (useEdges && m !== undefined) {
    const maxM = (n * (n - 1)) / 2;
    if (m > maxM) {
      el.textContent = `Infeasible: m=${m} > max ${maxM}`;
      el.dataset.warn = 'true';
    } else {
      el.textContent = `Max edges for n=${n}: ${maxM}`;
    }
    return;
  }
  el.textContent = `Simple graph range: 0..${(n * (n - 1)) / 2} edges`;
}

function updateEngineBadge(status, text, title) {
  const badge = $('engine-badge');
  if (!badge) return;
  badge.dataset.engine = status;
  badge.textContent = text;
  badge.title = title;
}

/** Say, where it stays visible, that nothing can be computed. */
function showEngineError(error) {
  console.warn(`findagraph.wasm: ${error}`);
  const box = $('engine-error');
  if (box) box.hidden = false;
  for (const job of Object.keys(state.propStatus)) state.propStatus[job] = 'failed';
  refreshAnalysis();
}

function engineMissingMessage() {
  return getWasmError() ? 'The engine did not load' : 'The engine is still loading';
}

/** Load the engine and fill in everything that depends on it. */
async function startEngine() {
  if (!(await initWasm())) {
    updateEngineBadge('failed', 'no engine', getWasmError());
    showEngineError(getWasmError());
    return;
  }
  vocabulary = wasmListVocabulary();
  properties = withNames(wasmListProperties());
  words = formulaWords(properties, vocabulary);
  propertyMap = new Map(properties.map((p) => [p.id, p]));
  updateEngineBadge('wasm', 'WASM', 'Running the Rust engine, findagraph.wasm');
  populateFormulaPresets();
  populateConstructions();
  populatePropGroups();
  populatePropConstraintPicker();
  kindsView.start();
  if (state.activeView === 'combinations') combinationsView.show();
  updateFormulaStatus();
  analyzeGraph();
  renderPropsRegistry();
  // The query may have been typed while the engine was loading.
  if ($('query-input').value.trim()) readQuery();
  else constraintsChanged();
}

function classifyUnsatTheorem(reason = '', derivation = []) {
  // The theorem engine (src/theory.rs) names the result it used; the rules below are recognized
  // by their wording.
  const result = /^No graph has: (.*) \((results? \d+(?: to \d+)?)\)\. (.*)$/s.exec(reason);
  if (result) {
    return {
      title: `No graph has: ${result[1]}`,
      tag: `Impossible graphs · ${result[2]}`,
      statement: result[3],
      lean: false,
    };
  }
  if (reason === 'The requirements contradict each other by definition') {
    return {
      title: 'Contradiction by definition',
      tag: 'Definitions',
      statement: 'The definitions of these properties already exclude the combination.',
      lean: false,
    };
  }
  const hay = `${reason} ${derivation.join(' ')}`.toLowerCase();
  if (hay.includes('moore')) {
    return {
      title: 'Moore Bound',
      tag: 'Lemma · Girth',
      statement: 'A k-regular graph of girth g must contain at least M(k, g) vertices (odd g: 1 + k Σ(k−1)^i; even g: 2 Σ(k−1)^i).',
      lean: false,
    };
  }
  if (hay.includes('mantel')) {
    return {
      title: "Mantel's Theorem",
      tag: 'Theorem · Turán (1907)',
      statement: 'Every triangle-free simple graph on n vertices has at most ⌊n² / 4⌋ edges.',
      lean: true,
    };
  }
  if (hay.includes('2n - 4') || hay.includes('2*n - 4')) {
    return {
      title: "Euler's Planar Formula (Triangle-Free)",
      tag: 'Corollary · Planarity',
      statement: 'Every simple planar triangle-free (or bipartite) graph with n ≥ 3 satisfies m ≤ 2n − 4.',
      lean: true,
    };
  }
  if (hay.includes('3n - 6') || hay.includes('3*n - 6') || hay.includes('euler')) {
    return {
      title: "Euler's Planar Formula",
      tag: 'Theorem · Planarity',
      statement: 'Every simple planar graph with n ≥ 3 vertices satisfies m ≤ 3n − 6.',
      lean: true,
    };
  }
  if (hay.includes('handshaking') || hay.includes('is odd') || hay.includes('2*m')) {
    return {
      title: 'Handshaking Lemma',
      tag: 'Lemma · Degree Sum',
      statement: 'In every finite undirected graph, Σ deg(v) = 2m, so the sum of vertex degrees must be even.',
      lean: true,
    };
  }
  if (hay.includes('erdős–gallai') || hay.includes('erdos-gallai') || hay.includes('not graphical')) {
    return {
      title: 'Erdős–Gallai Theorem',
      tag: 'Theorem · Graphicality',
      statement: 'A sorted degree sequence d₁ ≥ … ≥ dₙ is realizable by a simple graph iff its sum is even and every prefix satisfies the EG inequality.',
      lean: false,
    };
  }
  if (hay.includes('bipartite') && hay.includes('regular') && hay.includes('even')) {
    return {
      title: 'Regular Bipartite Parity Lemma',
      tag: 'Lemma · Bipartite',
      statement: 'For a k-regular bipartite graph with k ≥ 1, |A|·k = |B|·k forces |A| = |B|, so n must be even.',
      lean: false,
    };
  }
  if (hay.includes('connected') && (hay.includes('n - 1') || hay.includes('0-regular'))) {
    return {
      title: 'Connectivity Edge Bound',
      tag: 'Lemma · Trees',
      statement: 'Every connected graph on n ≥ 2 vertices contains a spanning tree and therefore requires at least m ≥ n − 1 edges.',
      lean: true,
    };
  }
  if (hay.includes('vizing') || hay.includes('kőnig') || hay.includes('chromatic index')) {
    return {
      title: "Vizing's / Kőnig's Theorem",
      tag: 'Theorem · Edge Coloring',
      statement: "The chromatic index χ′(G) lies in {Δ, Δ + 1}, and equals Δ for all bipartite graphs.",
      lean: false,
    };
  }
  if (hay.includes('bridgeless') && hay.includes('1-regular')) {
    return {
      title: 'Bridgeless Matching Lemma',
      tag: 'Lemma · Connectivity',
      statement: 'Every edge of a 1-regular graph (a disjoint union of K₂ components) is a bridge, so it cannot be bridgeless for n ≥ 2.',
      lean: false,
    };
  }
  if (hay.includes('hamiltonian')) {
    return {
      title: 'Hamiltonian Necessary Condition',
      tag: 'Lemma · Cycles',
      statement: 'Any Hamiltonian graph on n ≥ 3 vertices must be 2-connected, bridgeless, and have minimum degree δ ≥ 2.',
      lean: false,
    };
  }
  if (hay.includes('chromatic')) {
    return {
      title: 'Chromatic Number Bound',
      tag: 'Theorem · Coloring',
      statement: 'A simple graph satisfies ω(G) ≤ χ(G) ≤ Δ(G) + 1 (and χ(G) ≤ 2 for bipartite graphs).',
      lean: false,
    };
  }
  if (hay.includes('clique')) {
    return {
      title: 'Clique Number Bound',
      tag: 'Lemma · Subgraphs',
      statement: 'A graph with clique number ω satisfies ω ≤ Δ + 1, ω ≤ 2 if triangle-free/bipartite, and ω ≤ 4 if planar.',
      lean: false,
    };
  }
  if (hay.includes('spectral gap')) {
    return {
      title: 'Spectral Gap Upper Bound',
      tag: 'Theorem · Spectral',
      statement: 'Eigenvalue interlacing and trace identities bound the spectral gap of simple regular graphs.',
      lean: false,
    };
  }
  if (hay.includes('exceeds maximum simple graph edges') || hay.includes('strictly less than n')) {
    return {
      title: 'Simple Graph Degree / Edge Bound',
      tag: 'Lemma · Simple Graph',
      statement: 'A simple graph on n vertices has max degree Δ ≤ n − 1 and at most n(n − 1) / 2 edges.',
      lean: true,
    };
  }
  return {
    title: 'Necessary-Condition Contradiction',
    tag: 'Propagator · UNSAT',
    statement: reason || 'These constraints are mutually inconsistent for all simple graphs.',
    lean: false,
  };
}

function renderUnsatProofCard(unsat) {
  const card = $('unsat-proof-card');
  if (!card) return;
  if (!unsat || !unsat.unsat) {
    card.hidden = true;
    return;
  }
  const info = classifyUnsatTheorem(unsat.reason, unsat.derivation || []);
  const titleEl = $('unsat-theorem-title');
  const tagEl = $('unsat-theorem-tag');
  const stmtEl = $('unsat-theorem-statement');
  const chipsEl = $('unsat-conflicting');
  const derivEl = $('unsat-derivation');
  const leanBtn = $('unsat-lean-link');

  if (titleEl) titleEl.textContent = info.title;
  if (tagEl) tagEl.textContent = info.tag;
  if (stmtEl) stmtEl.textContent = info.statement;

  if (chipsEl) {
    chipsEl.replaceChildren();
    for (const c of unsat.conflicting || []) {
      const chip = document.createElement('span');
      chip.className = 'unsat-chip';
      chip.textContent = c;
      chipsEl.appendChild(chip);
    }
  }

  if (derivEl) {
    derivEl.replaceChildren();
    const lines = (unsat.derivation && unsat.derivation.length > 0)
      ? unsat.derivation
      : [unsat.reason];
    for (const step of lines) {
      const li = document.createElement('li');
      li.textContent = step;
      derivEl.appendChild(li);
    }
  }

  if (leanBtn) {
    leanBtn.hidden = !info.lean;
  }
  card.hidden = false;
}

function buildWasmSynthRequest(spec, cfg = null) {
  const formulas = [
    ...(spec.regular && spec.k === undefined ? ['is_regular'] : []),
    ...state.activeFormulas.map((f) => f.src),
    ...state.activePropConstraints.map(propConstraintToFormula),
  ];
  return {
    n: spec.n,
    regular: spec.regular ? spec.k ?? null : null,
    m: spec.edges ?? null,
    connected: Boolean(spec.connected),
    bridgeless: Boolean(spec.bridgeless),
    triangle_free: Boolean(spec.triangle_free),
    bipartite: Boolean(spec.bipartite),
    girth_min: spec.girth_min ?? null,
    diameter_max: spec.diameter_max ?? null,
    diameter_eq: spec.diameter_eq ?? null,
    min_deg: spec.min_deg ?? null,
    max_deg: spec.max_deg ?? null,
    max_iters: cfg?.budget ?? 6000,
    restarts: cfg?.restarts ?? 3,
    seed: cfg?.seed ?? 42,
    formulas,
  };
}

/** Show the consequences of a changed constraint, and the query that says the same. */
function constraintsChanged() {
  if ($('synth-status').dataset.state === 'error') setSynthStatus('idle', 'Idle');
  updateBaseConstraintHint();
  updateCertificatePanel();
  writeQuery();
  runLiveFeasibilityCheck();
}

/** The query for what the controls show. */
function queryOfControls() {
  return wasmWriteQuery(buildWasmSynthRequest(readConstraintsFromForm(), readSolverSettings()));
}

/** Write the query, unless the field already says the same in other words. */
function writeQuery() {
  if (!isWasmReady()) return;
  const text = queryOfControls();
  if (text === state.query) return;
  state.query = text;
  $('query-input').value = text;
  fitQueryInput();
  showQueryError(readOptionalInt('c-n') === undefined ? NO_ORDER : null);
}

function showQueryError(error) {
  state.queryError = error;
  const el = $('query-error');
  el.hidden = !error;
  el.textContent = error ?? '';
  $('query-input').setAttribute('aria-invalid', String(Boolean(error)));
}

function fitQueryInput() {
  const input = $('query-input');
  input.style.blockSize = 'auto';
  input.style.blockSize = `${input.scrollHeight + input.offsetHeight - input.clientHeight}px`;
}

/** Set the controls to what the query says. They stay as they are while it has a mistake. */
function readQuery() {
  const parsed = wasmParseQuery($('query-input').value);
  if (!parsed.ok) {
    showQueryError(parsed.error);
    return;
  }
  const { controls } = parsed;
  for (const [key, id] of Object.entries(NUMBER_CONTROLS)) $(id).value = controls[key] ?? '';
  for (const [key, id] of Object.entries(FLAG_CONTROLS)) $(id).checked = key in controls;
  for (const [key, [box, id]] of Object.entries(OPTIONAL_CONTROLS)) {
    $(box).checked = key in controls;
    $(id).disabled = !(key in controls);
    if (key in controls) $(id).value = controls[key];
  }
  for (const [key, ids] of Object.entries(SETTING_CONTROLS)) {
    for (const id of ids) $(id).value = controls[key] ?? $(id).defaultValue;
  }
  state.activePropConstraints = parsed.constraints.map(({ name, op, target, boolean }) => ({
    uid: state.uidCounter++,
    propId: name,
    label: (propertyMap.get(name) ?? properties.find((p) => p.base === name.split('(')[0]))?.label ?? name,
    kind: boolean ? 'bool' : 'num',
    op,
    target: target ?? undefined,
  }));
  state.activeFormulas = parsed.formulas.map((f) => ({ uid: state.uidCounter++, ...f }));
  requestDraftValues([...certificateProps()]);
  state.query = queryOfControls();
  constraintsChanged();
  showQueryError(controls.n === undefined ? NO_ORDER : null);
}

function runLiveFeasibilityCheck() {
  if (!isWasmReady()) return null;
  const spec = readConstraintsFromForm();
  const res = wasmCheckFeasibility(buildWasmSynthRequest(spec));
  if (res && res.ok && res.unsat) {
    renderUnsatProofCard(res);
    return res;
  }
  renderUnsatProofCard(null);
  return null;
}

async function startWasmSynthesizer(spec, cfg) {
  $('btn-synth-run') && ($('btn-synth-run').disabled = true);
  $('btn-synth-stop') && ($('btn-synth-stop').disabled = false);
  setSynthStatus('running', 'Solving (Rust WASM)…', 0, null, null);

  let outcome;
  try {
    outcome = await searcher.run(buildWasmSynthRequest(spec, cfg));
  } catch (ex) {
    outcome = { res: { ok: false, error: ex instanceof Error ? ex.message : String(ex) }, elapsedMs: 0 };
  }
  if (!outcome) return; // Stopped, reset, or replaced by a newer search.
  stopSynthesizer();
  const { res, elapsedMs } = outcome;

  if (!res || !res.ok) {
    const msg = res?.error || 'WASM solver error';
    runLiveFeasibilityCheck();
    setSynthStatus('error', msg, 0, null, null);
    showToast(msg, 3200);
    return;
  }

  if (res.unsat) {
    const msLabel = fmtMs(elapsedMs);
    renderUnsatProofCard(res);
    setSynthStatus('unsat', `Proven impossible (WASM · ${msLabel})`, 0, null, null);
    showToast(`Mathematically impossible (${msLabel}) — see proof card`, 3200);
    return;
  }

  runLiveFeasibilityCheck();
  try {
    const g = decodeGraph6(res.graph6);
    const msLabel = fmtMs(elapsedMs);
    if (res.found) {
      setSynthStatus('solved', `Witness found (WASM · ${msLabel})`, res.iterations, 0, 0);
      setGraph(g, { name: `Witness (n=${g.n})`, sourceId: '', relayout: true, layout: 'auto', updateHash: true });
      showToast(`Rust WASM witness in ${res.iterations} steps (${msLabel})`);
    } else {
      setSynthStatus('unsat', `Limit reached (WASM · ${msLabel})`, res.iterations, res.energy, res.energy);
      setGraph(g, { name: `Best candidate (E=${fmtNum(res.energy, 2)})`, sourceId: '', relayout: true, layout: 'auto', updateHash: true });
      showToast(`WASM ran ${res.iterations} steps (${msLabel}) — showing best candidate. More steps may help.`, 3200);
    }
    return;
  } catch (ex) {
    const msg = ex instanceof Error ? ex.message : String(ex);
    setSynthStatus('error', msg, 0, null, null);
    showToast(msg, 3000);
    return;
  }
}

function startSynthesizer() {
  stopSynthesizer();
  const spec = readConstraintsFromForm();
  const cfg = readSolverSettings();

  if (spec.n > MAX_N) {
    const msg = tooLargeMessage(spec.n);
    renderUnsatProofCard(null);
    setSynthStatus('error', msg, 0, null, null);
    showToast(msg, 3200);
    return;
  }

  if (!isWasmReady()) {
    showToast(engineMissingMessage(), 2600);
    return;
  }
  if (state.queryError) {
    setSynthStatus('error', 'The query has a mistake', 0, null, null);
    $('query-input').focus();
    return;
  }
  startWasmSynthesizer(spec, cfg);
}

function resetConstraints() {
  stopSynthesizer();
  $('synth-form').reset();
  for (const [box, id] of Object.values(OPTIONAL_CONTROLS)) $(id).disabled = !$(box).checked;
  state.activeFormulas = [];
  state.activePropConstraints = [];
  populatePropConstraintPicker();
  setSynthStatus('idle', 'Idle', 0, null, null);
  loadFamily('petersen', null, false);
  state.query = null;
  constraintsChanged();
}

/* -------------------------------------------------------------------------- */
/*  Family Atlas & Grouped Selects                                            */
/* -------------------------------------------------------------------------- */

function populateGroupedFamilySelect(selectEl, selectedId = 'petersen', includeCustomPlaceholder = false) {
  if (!selectEl) return;
  selectEl.replaceChildren();
  if (includeCustomPlaceholder) {
    const customOpt = document.createElement('option');
    customOpt.value = '';
    customOpt.textContent = 'Custom / imported';
    customOpt.disabled = true;
    customOpt.hidden = true;
    selectEl.appendChild(customOpt);
  }
  for (const cat of FAMILY_CATEGORIES) {
    const group = document.createElement('optgroup');
    group.label = cat;
    const fams = GRAPH_FAMILIES.filter((f) => f.category === cat);
    for (const f of fams) {
      const opt = document.createElement('option');
      opt.value = f.id;
      opt.textContent = f.name;
      if (f.id === selectedId) opt.selected = true;
      group.appendChild(opt);
    }
    selectEl.appendChild(group);
  }
}

function renderBuilderParams(kind) {
  const container = $('builder-params');
  if (!container) return;
  container.replaceChildren();

  const fam = getFamily(kind);
  const params = fam?.params || [];
  for (const p of params) {
    const wrap = document.createElement('div');
    wrap.className = p.type === 'intlist' || p.key === 'degrees' || p.key === 'jumps'
      ? 'field-stack field-full'
      : 'field-stack';

    const label = document.createElement('label');
    label.className = 'field-label';
    label.htmlFor = `bp-${p.key}`;
    label.textContent = p.label;

    const input = document.createElement('input');
    input.id = `bp-${p.key}`;
    input.name = p.key;
    input.dataset.paramKey = p.key;
    input.dataset.paramType = p.type;

    if (p.type === 'text' || p.type === 'intlist' || Array.isArray(p.default)) {
      input.type = 'text';
      input.className = 'input-text';
      input.value = Array.isArray(p.default) ? p.default.join(', ') : String(p.default ?? '');
    } else {
      input.type = 'number';
      input.className = 'input-num';
      if (p.min !== undefined) input.min = String(p.min);
      if (p.max !== undefined) input.max = String(p.max);
      if (p.step !== undefined) input.step = String(p.step);
      input.value = p.default !== undefined ? String(p.default) : '';
    }

    wrap.append(label, input);
    container.appendChild(wrap);
  }
}

function readBuilderParams(kind) {
  const fam = getFamily(kind);
  const params = {};
  for (const p of fam?.params || []) {
    const el = $(`bp-${p.key}`);
    if (!el) continue;
    const raw = el.value.trim();
    if (p.type === 'intlist' || Array.isArray(p.default)) {
      const nums = raw.split(/[,\s]+/).filter(Boolean).map(Number);
      if (nums.some((x) => !Number.isInteger(x) || x < 0)) {
        throw new Error(`Invalid integer list for ${p.label}`);
      }
      params[p.key] = nums;
    } else if (p.type === 'text') {
      params[p.key] = raw;
    } else {
      const num = Number(raw);
      if (!Number.isFinite(num)) {
        throw new Error(`Invalid number for ${p.label}`);
      }
      params[p.key] = num;
    }
  }
  return params;
}

function loadFamily(id, customParams = null, switchToWorkbench = false) {
  const fam = getFamily(id);
  if (!fam) return;
  try {
    const g = buildFamily(id, customParams || undefined);
    const coords = canonicalCoords(id, g.n);
    const nextLayout = coords ? 'canonical' : 'auto';
    stopSynthesizer();
    setLayoutButtonState(nextLayout);
    setGraph(g, {
      name: fam.name,
      sourceId: id,
      layout: nextLayout,
      canonicalCoords: coords || undefined,
      relayout: true,
      updateHash: true,
    });
    const sel = $('specimen-select');
    if (sel && sel.value !== id) sel.value = id;
    const kindSel = $('builder-kind');
    if (kindSel && kindSel.value !== id) {
      kindSel.value = id;
      renderBuilderParams(id);
    }
    if (switchToWorkbench) {
      setView('synthesize');
    }
  } catch (ex) {
    showToast(ex instanceof Error ? ex.message : String(ex), 3000);
  }
}

function renderFamiliesCatPills() {
  const wrap = $('families-cat-pills');
  if (!wrap) return;
  wrap.replaceChildren();

  const mkPill = (catKey, label) => {
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'seg-btn';
    btn.dataset.familyCat = catKey;
    btn.setAttribute('aria-pressed', state.familyCategory === catKey ? 'true' : 'false');
    btn.textContent = label;
    btn.addEventListener('click', () => {
      state.familyCategory = catKey;
      wrap.querySelectorAll('[data-family-cat]').forEach((b) => {
        b.setAttribute('aria-pressed', b === btn ? 'true' : 'false');
      });
      renderFamiliesGrid();
    });
    wrap.appendChild(btn);
  };

  mkPill('all', `All (${GRAPH_FAMILIES.length})`);
  for (const cat of FAMILY_CATEGORIES) {
    const cnt = GRAPH_FAMILIES.filter((f) => f.category === cat).length;
    mkPill(cat, `${cat} (${cnt})`);
  }
}

function renderFamiliesGrid() {
  const grid = $('families-grid');
  const countEl = $('families-count');
  if (!grid) return;
  const query = ($('families-search')?.value || '').trim().toLowerCase();

  const filtered = GRAPH_FAMILIES.filter((f) => {
    if (state.familyCategory !== 'all' && f.category !== state.familyCategory) return false;
    if (query) {
      const hay = `${f.name} ${f.category} ${f.desc} ${f.id}`.toLowerCase();
      if (!hay.includes(query)) return false;
    }
    return true;
  });

  if (countEl) {
    countEl.textContent = `${filtered.length} / ${GRAPH_FAMILIES.length} families`;
  }

  grid.replaceChildren();
  for (const fam of filtered) {
    const card = document.createElement('article');
    card.className = 'family-card';

    const head = document.createElement('div');
    head.className = 'family-card-head';
    const title = document.createElement('h3');
    title.className = 'family-card-title';
    title.textContent = fam.name;
    const cat = document.createElement('span');
    cat.className = 'family-card-cat';
    cat.textContent = fam.category;
    head.append(title, cat);

    const desc = document.createElement('p');
    desc.className = 'family-card-desc';
    desc.textContent = fam.desc;

    const foot = document.createElement('div');
    foot.className = 'family-card-foot';
    const paramSummary = document.createElement('span');
    paramSummary.className = 'family-card-params';
    paramSummary.textContent = fam.params.length === 0
      ? 'fixed'
      : fam.params.map((p) => `${p.key}=${Array.isArray(p.default) ? `[${p.default.join(',')}]` : p.default}`).join(' · ');

    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'btn-secondary btn-sm';
    btn.textContent = 'Load';
    btn.addEventListener('click', () => loadFamily(fam.id, null, true));

    foot.append(paramSummary, btn);
    card.append(head, desc, foot);
    grid.appendChild(card);
  }
}

/* -------------------------------------------------------------------------- */
/*  Core Graph Update & Property Inspector Rendering                          */
/* -------------------------------------------------------------------------- */

function setGraph(g, opts = {}) {
  state.graph = g;
  state.drawing = drawingData(g);
  analyzeGraph();
  if (opts.name !== undefined) state.name = opts.name;
  if (opts.sourceId !== undefined) state.sourceId = opts.sourceId;
  if (opts.layout) state.layout = opts.layout;

  if (opts.updateHash !== false) {
    syncUrlHash(state.drawing.graph6);
  }

  const sel = $('specimen-select');
  if (sel) {
    sel.value = state.sourceId || '';
  }

  const coords = opts.canonicalCoords !== undefined
    ? opts.canonicalCoords
    : (state.sourceId ? canonicalCoords(state.sourceId, g.n) : null);

  canvasCtrl?.setGraph(g, {
    layout: state.layout,
    canonicalCoords: coords || undefined,
    preservePositions: Boolean(opts.preservePositions),
    relayout: Boolean(opts.relayout),
    animate: Boolean(opts.relayout),
    bridges: state.drawing.bridges,
    coloring: state.drawing.colorClasses,
    degrees: state.drawing.degrees,
    showLabels: state.overlays.labels,
    showBridges: state.overlays.bridges,
    showBipartite: state.overlays.bipartite,
    showGrid: state.overlays.showGrid,
    nodeSize: state.overlays.nodeSize,
    nodeColor: state.overlays.nodeColor,
    edgeStyle: state.overlays.edgeStyle,
    mode: state.editMode ? 'edit' : 'view',
  });

  updateCertificatePanel();
  renderAdjacencyMatrix();
  if (state.activeTab === 'degree') renderActiveCharts();
}

function renderKV(container, items) {
  if (!container) return;
  container.replaceChildren();
  for (const [label, value] of items) {
    const wrap = document.createElement('div');
    wrap.className = 'kv-item';
    const dt = document.createElement('dt');
    dt.textContent = label;
    const dd = document.createElement('dd');
    dd.textContent = value;
    wrap.append(dt, dd);
    container.appendChild(wrap);
  }
}

/** Certificate rows for the options of the form, whose `ok` is null while a value is missing. */
function checkBaseConstraints(spec) {
  const props = state.allProps;
  const rows = [];
  const check = (key, name, formula, describe) => {
    if (spec[key] === undefined) return;
    const known = BASE_CONSTRAINT_PROPS[key].every((id) => props[id] !== undefined);
    rows.push({ label: `${name} (actual ${known ? describe() : '?'})`, ok: holds(formula) });
  };
  const degree = () =>
    props.is_regular ? `${props.min_degree}-regular` : `deg ${props.min_degree}..${props.max_degree}`;

  check('n', 'Vertices (n)', `order == ${spec.n}`, () => props.order);
  check(
    'regular',
    spec.k === undefined ? 'Regular' : `${spec.k}-regular`,
    spec.k === undefined ? 'is_regular' : `is_regular && min_degree == ${spec.k}`,
    degree,
  );
  check('edges', 'Edges (m)', `size == ${spec.edges}`, () => props.size);
  check('min_deg', `δ ≥ ${spec.min_deg}`, `min_degree >= ${spec.min_deg}`, () => props.min_degree);
  check('max_deg', `Δ ≤ ${spec.max_deg}`, `max_degree <= ${spec.max_deg}`, () => props.max_degree);
  check(
    'connected',
    'Connected',
    'is_connected',
    () => (props.is_connected ? 'connected' : `${props.num_components} comps`),
  );
  check(
    'bridgeless',
    'Bridgeless',
    'is_bridgeless',
    () => (props.num_bridges > 0 || props.is_bridgeless ? `${props.num_bridges} bridges` : 'disconnected'),
  );
  check('bipartite', 'Bipartite', 'is_bipartite', () => (props.is_bipartite ? 'bipartite' : 'odd cycle'));
  check('triangle_free', 'Triangle-free', 'num_triangles == 0', () => `${props.num_triangles} triangles`);
  check('girth_min', `Girth ≥ ${spec.girth_min}`, `girth >= ${spec.girth_min}`, () => propText('girth'));
  check(
    'diameter_max',
    `Diameter ≤ ${spec.diameter_max}`,
    `diameter <= ${spec.diameter_max}`,
    () => propText('diameter'),
  );
  check(
    'diameter_eq',
    `Diameter = ${spec.diameter_eq}`,
    `diameter == ${spec.diameter_eq}`,
    () => propText('diameter'),
  );
  return rows;
}

function updateCertificatePanel() {
  const list = $('certificate-list');
  const summary = $('cert-summary');
  const badge = $('inspector-badge');
  if (!state.graph) return;

  const rows = checkBaseConstraints(readConstraintsFromForm());

  for (const f of state.activeFormulas) {
    rows.push({ label: `formula: ${f.src}`, ok: holds(f.src) });
  }

  for (const c of state.activePropConstraints) {
    const res = evalPropConstraint(c);
    const lbl = c.kind === 'bool'
      ? `${c.propId} == ${c.op} (${res.actual})`
      : `${c.propId} ${c.op} ${fmtNum(c.target, 3)} (${res.actual})`;
    rows.push({ label: lbl, ok: res.ok });
  }

  const total = rows.length;
  const passed = rows.filter((r) => r.ok).length;
  const failed = rows.filter((r) => r.ok === false).length;

  if (summary) summary.textContent = `${passed}/${total} passed`;
  if (badge) {
    if (total === 0) {
      badge.dataset.status = 'neutral';
      badge.textContent = 'No constraints';
    } else if (passed === total) {
      badge.dataset.status = 'pass';
      badge.textContent = 'Satisfied';
    } else if (failed === 0) {
      badge.dataset.status = 'neutral';
      badge.textContent = `${total - passed} unknown`;
    } else {
      badge.dataset.status = 'fail';
      badge.textContent = `${failed} violated`;
    }
  }

  if (!list) return;
  list.replaceChildren();
  for (const r of rows) {
    const li = document.createElement('li');
    li.className = 'cert-item';
    li.dataset.ok = okLabel(r.ok, 'true', 'false', 'unknown');

    const label = document.createElement('span');
    label.className = 'cert-item-label';
    label.textContent = r.label;

    const status = document.createElement('span');
    status.className = 'cert-item-status';
    status.textContent = okLabel(r.ok, 'PASS', 'FAIL', '?');

    li.append(label, status);
    list.appendChild(li);
  }

  renderActiveFormulaPills();
  renderActivePropConstraintPills();
  updateFormulaStatus();
  if ($('props-cat-filter')?.value === 'failing') renderPropsRegistry();
}

/** Whether the value of a property violates an active constraint on it. */
function failsConstraint(name) {
  return state.activePropConstraints.some((c) => c.propId === name && evalPropConstraint(c).ok === false);
}

function fillPropCell(cell, p) {
  cell.dataset.fail = String(failsConstraint(p.name));
  renderValue(cell, p.name, state.allProps[p.name], state.propStatus[p.name], () => retryProperty(p.name));
}

function renderPropsRegistry() {
  const container = $('props-registry-container');
  const countEl = $('props-count');
  if (!container) return;

  const query = ($('props-search')?.value || '').trim().toLowerCase();
  const cat = $('props-cat-filter')?.value || 'all';

  const filtered = properties.filter((p) =>
    cat === 'failing'
      ? failsConstraint(p.name) && matchesFilter(p, 'all', query)
      : matchesFilter(p, cat, query));
  if (countEl) countEl.textContent = `${filtered.length} / ${properties.length}`;

  propCells = renderPropertyList(container, filtered, {
    kind: 'simple',
    isOpen: (_, index) => query !== '' || cat !== 'all' || index < 2,
    fill: fillPropCell,
    onRename: (p) => requestValues([p.name]),
    onUse: (p) => addActivePropConstraint(p),
    useLabel: (p) => `Require ${p.name} to keep this value`,
  });
}

/** Comma-separated eigenvalues, leaving out the middle of very long lists. */
function formatEigenvalues(vals) {
  if (vals.length <= 400) return vals.map(fmtEig).join(', ');
  const ends = [vals.slice(0, 200), vals.slice(-200)].map((part) => part.map(fmtEig).join(', '));
  return `${ends[0]}, … (${vals.length - 400} more) …, ${ends[1]}`;
}

/** Degree sequence as text, grouping equal degrees when there are many vertices. */
function formatDegreeSequence(seq) {
  if (seq.length <= 64) return `[${seq.join(', ')}]`;
  const counts = new Map();
  for (const d of seq) counts.set(d, (counts.get(d) || 0) + 1);
  return Array.from(counts, ([d, c]) => `${d} (×${c})`).join(', ');
}

function renderActiveCharts() {
  if (!state.graph) return;

  const job = SPECTRUM_JOBS[state.spectrumMode];
  const vals = state.spectra[job] ?? [];
  const specEl = $('spectrum-plot');
  if (specEl) renderSpectrum(specEl, vals, { mode: state.spectrumMode });

  const specVals = $('spectrum-values');
  if (specVals) {
    const status = state.propStatus[job];
    if (status === 'pending') {
      specVals.textContent = 'Computing…';
    } else if (status === 'slow') {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'prop-retry-btn';
      btn.textContent = 'Stopped after 10 seconds. Compute without a time limit ↻';
      btn.addEventListener('click', () => retryProperty(job));
      specVals.replaceChildren(btn);
    } else if (status === 'failed') {
      specVals.textContent = 'Not available';
    } else {
      specVals.textContent = formatEigenvalues(vals);
    }
  }

  const degEl = $('degree-chart');
  if (degEl) {
    renderDegreeChart(degEl, state.drawing.degrees);
  }
}

function renderAdjacencyMatrix() {
  const note = $('adj-note');
  const wrap = $('adj-matrix');
  const g = state.graph;
  if (!wrap || !g) return;

  wrap.replaceChildren();
  if (g.n > 24) {
    if (note) note.textContent = `Hidden for n=${g.n} (> 24)`;
    const p = document.createElement('p');
    p.className = 'muted-note';
    p.textContent = 'Adjacency matrix view is shown for graphs with at most 24 vertices.';
    wrap.appendChild(p);
    return;
  }

  if (note) note.textContent = `${g.n} × ${g.n} symmetric`;
  const table = document.createElement('table');
  table.className = 'adj-table';

  const thead = document.createElement('thead');
  const hr = document.createElement('tr');
  hr.appendChild(document.createElement('th'));
  for (let j = 0; j < g.n; j++) {
    const th = document.createElement('th');
    th.scope = 'col';
    th.textContent = String(j);
    hr.appendChild(th);
  }
  thead.appendChild(hr);
  table.appendChild(thead);

  const tbody = document.createElement('tbody');
  for (let i = 0; i < g.n; i++) {
    const tr = document.createElement('tr');
    const rh = document.createElement('th');
    rh.scope = 'row';
    rh.textContent = String(i);
    tr.appendChild(rh);
    for (let j = 0; j < g.n; j++) {
      const td = document.createElement('td');
      const one = hasEdge(g, i, j);
      td.className = one ? 'adj-one' : 'adj-zero';
      td.textContent = one ? '1' : '0';
      tr.appendChild(td);
    }
    tbody.appendChild(tr);
  }
  table.appendChild(tbody);
  wrap.appendChild(table);
}

/** Update the title and the short lists of values. */
function renderSummary() {
  if (!state.graph) return;
  const { n, m, graph6 } = state.drawing;
  const props = state.allProps;

  const titleEl = $('graph-title');
  if (titleEl) titleEl.textContent = state.name;
  const metaEl = $('graph-meta');
  if (metaEl) {
    const drawn = canvasCtrl?.getState().m ?? m;
    const parts = [`n=${n}`, drawn < m ? `m=${m} (${drawn} drawn)` : `m=${m}`];
    if (props.is_regular) parts.push(`${propText('min_degree')}-regular`);
    if (Number.isFinite(props.girth)) parts.push(`g=${props.girth}`);
    if (Number.isFinite(props.diameter)) parts.push(`diam=${props.diameter}`);
    metaEl.textContent = parts.join(' · ');
  }

  const inspName = $('inspector-name');
  if (inspName) inspName.textContent = state.name;
  const g6Short = $('inspector-g6-short');
  if (g6Short) g6Short.textContent = graph6.length > 16 ? `${graph6.slice(0, 15)}…` : graph6;
  const g6Pre = $('inspector-g6');
  if (g6Pre) {
    g6Pre.textContent = graph6.length > MAX_LINK_GRAPH6
      ? `${graph6.slice(0, 200)}… (${graph6.length} characters, use Copy for all)`
      : graph6;
  }

  const list = (ids, digits) => ids.map((id) => propText(id, digits)).join(' / ');

  // Compact top summary KV
  renderKV($('invariants-list'), [
    ['n / m', `${n} / ${m}`],
    ['δ / Δ', list(['min_degree', 'max_degree'])],
    ['Girth / Diam', list(['girth', 'diameter'])],
    ['ω / α / χ', list(['clique_number', 'independence_number', 'chromatic_number'])],
    ['ρ / Gap / λ₂', list(['spectral_radius', 'spectral_gap', 'algebraic_connectivity'], 2)],
    ['Energy E(G)', propText('graph_energy', 3)],
  ]);

  renderKV($('spectral-metrics-list'), [
    ['Radius ρ(A)', propText('spectral_radius', 4)],
    ['Spectral gap', propText('spectral_gap', 4)],
    ['Alg. conn. λ₂', propText('algebraic_connectivity', 4)],
    ['Energy E(G)', propText('graph_energy', 4)],
    ['Estrada EE(G)', propText('estrada_index', 2)],
  ]);

  const degSeqEl = $('degree-sequence');
  if (degSeqEl) degSeqEl.textContent = formatDegreeSequence(degreeSequence(state.graph));
  renderKV($('degree-summary'), [
    ['Min δ', propText('min_degree')],
    ['Max Δ', propText('max_degree')],
    ['Mean', propText('average_degree', 3)],
    ['Regular', props.is_regular ? `${propText('min_degree')}-reg` : props.is_regular === false ? 'No' : propText('is_regular')],
  ]);
}

/* -------------------------------------------------------------------------- */
/*  Exports & Display Controls                                                */
/* -------------------------------------------------------------------------- */

function exportSVGFile() {
  if (!canvasCtrl || !state.graph) return;
  const svg = canvasCtrl.exportSVG(state.graph, {
    showLabels: state.overlays.labels,
    showBridges: state.overlays.bridges,
    showBipartite: state.overlays.bipartite,
    nodeSize: state.overlays.nodeSize,
    nodeColor: state.overlays.nodeColor,
    edgeStyle: state.overlays.edgeStyle,
    bridges: state.drawing.bridges,
    coloring: state.drawing.colorClasses,
  });
  const blob = new Blob([svg], { type: 'image/svg+xml;charset=utf-8' });
  downloadBlob(blob, `${slugName(state.name)}.svg`);
  showToast('Exported SVG');
}

function exportPNGFile() {
  if (!canvasCtrl || !state.graph) return;
  const dataUrl = canvasCtrl.exportPNG({ scale: 2 });
  if (!dataUrl) {
    showToast('PNG export failed', 2500);
    return;
  }
  const a = document.createElement('a');
  a.href = dataUrl;
  a.download = `${slugName(state.name)}.png`;
  document.body.appendChild(a);
  a.click();
  a.remove();
  showToast('Exported PNG');
}

function setEditMode(enabled) {
  state.editMode = Boolean(enabled);
  const chk = $('opt-edit-mode');
  if (chk) chk.checked = state.editMode;
  const btn = $('btn-tool-edit');
  if (btn) btn.setAttribute('aria-pressed', state.editMode ? 'true' : 'false');
  const hint = $('edit-mode-hint');
  if (hint) hint.hidden = !state.editMode;
  canvasCtrl?.setMode(state.editMode ? 'edit' : 'view');
}

function setLayoutButtonState(layout) {
  document.querySelectorAll('[data-layout]').forEach((btn) => {
    btn.setAttribute('aria-pressed', btn.getAttribute('data-layout') === layout ? 'true' : 'false');
  });
}

function setLayoutMode(layout) {
  const valid = ['canonical', 'auto', 'circle', 'bipartite', 'spectral'].includes(layout)
    ? layout
    : 'auto';
  state.layout = valid;
  setLayoutButtonState(valid);
  const coords = state.sourceId ? canonicalCoords(state.sourceId, state.graph?.n || 0) : null;
  canvasCtrl?.setLayout(valid, { animate: true, canonicalCoords: coords || undefined });
}

function filterProofs() {
  const query = ($('proofs-filter')?.value || '').trim().toLowerCase();
  const mod = state.proofsModule;
  const rows = document.querySelectorAll('#proofs-tbody tr[data-module]');
  let visible = 0;

  rows.forEach((tr) => {
    const rowMod = tr.getAttribute('data-module') || '';
    const matchMod = mod === 'all' || rowMod === mod;
    const matchQuery = !query || tr.textContent.toLowerCase().includes(query);
    const show = matchMod && matchQuery;
    tr.hidden = !show;
    if (show) visible++;
  });

  const countEl = $('proofs-count');
  if (countEl) {
    countEl.textContent = `${visible} theorem${visible === 1 ? '' : 's'}`;
  }
}

/* -------------------------------------------------------------------------- */
/*  Event Wiring & Startup                                                    */
/* -------------------------------------------------------------------------- */

function bindEvents() {
  // View nav
  document.querySelectorAll('[data-view-btn]').forEach((btn) => {
    btn.addEventListener('click', () => setView(btn.getAttribute('data-view-btn')));
  });

  // Topbar specimen picker
  $('specimen-select')?.addEventListener('change', (e) => {
    loadFamily(e.target.value, null, false);
  });

  // Families atlas search
  $('families-search')?.addEventListener('input', renderFamiliesGrid);

  // Builder form
  const builderKind = $('builder-kind');
  builderKind?.addEventListener('change', () => renderBuilderParams(builderKind.value));
  $('builder-form')?.addEventListener('submit', (e) => {
    e.preventDefault();
    const kind = $('builder-kind')?.value;
    if (!kind) return;
    try {
      const params = readBuilderParams(kind);
      loadFamily(kind, params, false);
    } catch (ex) {
      showToast(ex instanceof Error ? ex.message : String(ex), 3000);
    }
  });
  $('construction-select')?.addEventListener('change', updateConstructionHint);
  $('btn-construction')?.addEventListener('click', applyConstruction);

  // Sync duplicate step budget inputs
  const syncBudget = (fromId, toId) => {
    const fromEl = $(fromId);
    const toEl = $(toId);
    if (!fromEl || !toEl) return;
    const handler = () => {
      if (toEl.value !== fromEl.value) toEl.value = fromEl.value;
    };
    fromEl.addEventListener('input', handler);
    fromEl.addEventListener('change', handler);
  };
  syncBudget('c-max-steps', 'solver-budget');
  syncBudget('solver-budget', 'c-max-steps');

  // Query
  const query = $('query-input');
  attachSuggestions(query, () => words, () => true);
  query.addEventListener('input', () => {
    fitQueryInput();
    if (isWasmReady()) readQuery();
  });
  query.addEventListener('keydown', (e) => {
    // A chosen suggestion has already used the key.
    if (e.key === 'Enter' && !e.shiftKey && !e.isComposing && !e.defaultPrevented) {
      e.preventDefault();
      startSynthesizer();
    }
  });

  // Formula bar
  $('formula-presets')?.addEventListener('change', (e) => {
    if (!e.target.value) return;
    const input = $('formula-input');
    if (input) input.value = e.target.value;
    e.target.value = '';
    updateDrafts();
    updateFormulaStatus();
  });
  $('formula-input')?.addEventListener('input', () => {
    updateDrafts();
    updateFormulaStatus();
  });
  attachSuggestions($('formula-input'), () => words, () => true);
  $('formula-input')?.addEventListener('keydown', (e) => {
    if ((e.metaKey || e.ctrlKey) && e.key === 'Enter') {
      e.preventDefault();
      addActiveFormula();
    }
  });
  $('btn-add-formula')?.addEventListener('click', addActiveFormula);

  // Property constraint builder
  $('prop-constraint-cat')?.addEventListener('change', populatePropConstraintPicker);
  $('prop-constraint-search')?.addEventListener('input', populatePropConstraintPicker);
  $('prop-constraint-picker')?.addEventListener('change', () => {
    renderPickerArguments();
    updateDrafts();
    syncPropConstraintOpUI();
  });
  $('prop-constraint-of')?.addEventListener('change', () => {
    updateDrafts();
    syncPropConstraintValue();
  });
  $('prop-constraint-val')?.addEventListener('input', (e) => {
    e.target.dataset.propId = pickedProperty()?.name ?? '';
  });
  $('prop-constraint-op')?.addEventListener('change', () => {
    const valInput = $('prop-constraint-val');
    if (valInput) {
      const op = $('prop-constraint-op')?.value;
      valInput.disabled = op === 'true' || op === 'false';
    }
  });
  $('btn-add-constraint')?.addEventListener('click', () => addActivePropConstraint());

  // Base synthesizer form
  const stepN = (delta) => {
    const nEl = $('c-n');
    if (!nEl) return;
    const cur = readOptionalInt('c-n') ?? 10;
    const next = Math.max(2, Math.min(MAX_N, cur + delta));
    nEl.value = String(next);
    constraintsChanged();
  };
  $('c-n-dec')?.addEventListener('click', () => stepN(-1));
  $('c-n-inc')?.addEventListener('click', () => stepN(1));

  $('c-regular')?.addEventListener('change', (e) => {
    const kEl = $('c-k');
    if (kEl) kEl.disabled = !e.target.checked;
    constraintsChanged();
  });
  $('c-use-edges')?.addEventListener('change', (e) => {
    const mEl = $('c-edges');
    if (mEl) mEl.disabled = !e.target.checked;
    constraintsChanged();
  });
  $('synth-form')?.addEventListener('input', (e) => {
    const t = e.target;
    if (t instanceof HTMLElement && t.closest('.active-pill')) {
      return;
    }
    constraintsChanged();
  });
  $('unsat-lean-link')?.addEventListener('click', () => setView('proofs'));
  $('synth-form')?.addEventListener('submit', (e) => {
    e.preventDefault();
    startSynthesizer();
  });
  $('btn-synth-stop')?.addEventListener('click', () => stopSynthesizer());
  $('btn-synth-preset-reset')?.addEventListener('click', resetConstraints);

  // Display & visual encoding
  $('opt-labels')?.addEventListener('change', (e) => {
    state.overlays.labels = e.target.checked;
    canvasCtrl?.setOptions({ showLabels: state.overlays.labels });
  });
  $('opt-bridges')?.addEventListener('change', (e) => {
    state.overlays.bridges = e.target.checked;
    canvasCtrl?.setOptions({ showBridges: state.overlays.bridges });
  });
  $('opt-bipartite')?.addEventListener('change', (e) => {
    state.overlays.bipartite = e.target.checked;
    canvasCtrl?.setOptions({ showBipartite: state.overlays.bipartite });
  });
  $('opt-show-grid')?.addEventListener('change', (e) => {
    state.overlays.showGrid = e.target.checked;
    const pane = $('canvas-pane');
    if (pane) pane.dataset.grid = state.overlays.showGrid ? 'true' : 'false';
    canvasCtrl?.setOptions({ showGrid: state.overlays.showGrid });
  });
  $('opt-node-size')?.addEventListener('change', (e) => {
    state.overlays.nodeSize = e.target.value;
    canvasCtrl?.setOptions({ nodeSize: state.overlays.nodeSize });
  });
  $('opt-node-color')?.addEventListener('change', (e) => {
    state.overlays.nodeColor = e.target.value;
    canvasCtrl?.setOptions({ nodeColor: state.overlays.nodeColor });
  });
  $('opt-edge-style')?.addEventListener('change', (e) => {
    state.overlays.edgeStyle = e.target.value;
    canvasCtrl?.setOptions({ edgeStyle: state.overlays.edgeStyle });
  });
  $('opt-edit-mode')?.addEventListener('change', (e) => setEditMode(e.target.checked));
  $('btn-clear-edges')?.addEventListener('click', () => {
    if (!state.graph) return;
    stopSynthesizer();
    setGraph(createGraph(state.graph.n), {
      name: `Empty E_${state.graph.n}`,
      sourceId: '',
      preservePositions: true,
      updateHash: true,
    });
  });
  $('btn-export-svg-left')?.addEventListener('click', exportSVGFile);

  // Canvas toolbar
  document.querySelectorAll('[data-layout]').forEach((btn) => {
    btn.addEventListener('click', () => setLayoutMode(btn.getAttribute('data-layout')));
  });
  $('btn-tool-edit')?.addEventListener('click', () => setEditMode(!state.editMode));
  $('btn-tool-relayout')?.addEventListener('click', () => canvasCtrl?.relayout({ animate: true }));
  $('btn-zoom-in')?.addEventListener('click', () => canvasCtrl?.zoomBy(1.25));
  $('btn-zoom-out')?.addEventListener('click', () => canvasCtrl?.zoomBy(0.8));
  $('btn-fit')?.addEventListener('click', () => canvasCtrl?.fitToView());

  // Property inspector filter
  $('props-search')?.addEventListener('input', renderPropsRegistry);
  $('props-cat-filter')?.addEventListener('change', renderPropsRegistry);

  // Inspector tabs (click + arrow keys)
  const tabs = Array.from(document.querySelectorAll('[data-tab]'));
  tabs.forEach((btn, idx) => {
    btn.addEventListener('click', () => setInspectorTab(btn.getAttribute('data-tab')));
    btn.addEventListener('keydown', (e) => {
      let nextIdx = -1;
      if (e.key === 'ArrowRight') nextIdx = (idx + 1) % tabs.length;
      else if (e.key === 'ArrowLeft') nextIdx = (idx - 1 + tabs.length) % tabs.length;
      else if (e.key === 'Home') nextIdx = 0;
      else if (e.key === 'End') nextIdx = tabs.length - 1;
      if (nextIdx >= 0) {
        e.preventDefault();
        tabs[nextIdx].focus();
        setInspectorTab(tabs[nextIdx].getAttribute('data-tab'));
      }
    });
  });

  // Spectrum matrix toggle
  document.querySelectorAll('[data-matrix]').forEach((btn) => {
    btn.addEventListener('click', () => {
      const mode = btn.getAttribute('data-matrix') === 'laplacian' ? 'laplacian' : 'adjacency';
      state.spectrumMode = mode;
      document.querySelectorAll('[data-matrix]').forEach((b) => {
        b.setAttribute('aria-pressed', b.getAttribute('data-matrix') === mode ? 'true' : 'false');
      });
      renderActiveCharts();
    });
  });

  // Copy & export
  $('btn-copy-g6-chip')?.addEventListener('click', () => {
    if (state.drawing) copyText(state.drawing.graph6, 'Copied graph6');
  });
  $('btn-copy-g6')?.addEventListener('click', () => {
    if (state.drawing) copyText(state.drawing.graph6, 'Copied graph6');
  });
  $('btn-copy-link')?.addEventListener('click', () => {
    if (!state.drawing) return;
    copyPermalink(state.drawing.graph6);
  });
  $('btn-export-svg')?.addEventListener('click', exportSVGFile);
  $('btn-export-png')?.addEventListener('click', exportPNGFile);

  // Proofs filter
  $('proofs-filter')?.addEventListener('input', filterProofs);
  document.querySelectorAll('[data-proof-module]').forEach((btn) => {
    btn.addEventListener('click', () => {
      state.proofsModule = btn.getAttribute('data-proof-module') || 'all';
      document.querySelectorAll('[data-proof-module]').forEach((b) => {
        b.setAttribute('aria-pressed', b === btn ? 'true' : 'false');
      });
      filterProofs();
    });
  });

  // Keyboard shortcuts
  window.addEventListener('keydown', (e) => {
    if (e.metaKey || e.ctrlKey || e.altKey) return;
    if (document.querySelector('dialog[open]')) return;
    const tag = e.target?.tagName?.toLowerCase();
    if (tag === 'input' || tag === 'textarea' || tag === 'select' || e.target?.isContentEditable) {
      return;
    }

    if (e.key === 'f') {
      e.preventDefault();
      canvasCtrl?.fitToView();
    } else if (e.key === 'e') {
      e.preventDefault();
      setEditMode(!state.editMode);
    } else if (e.key === 'r') {
      e.preventDefault();
      canvasCtrl?.relayout({ animate: true });
    } else if (e.key === 'g') {
      e.preventDefault();
      openDialog('dialog-graph6');
    } else if (e.key === '?') {
      e.preventDefault();
      openDialog('dialog-help');
    } else if (e.key === 'Escape') {
      state.selectedVertex = null;
      canvasCtrl?.clearSelection();
    }
  });

  window.addEventListener('resize', () => {
    fitQueryInput();
    if ((state.activeView === 'synthesize' || state.activeView === 'inspect') &&
      (state.activeTab === 'spectrum' || state.activeTab === 'degree')) {
      renderActiveCharts();
    }
  });

  window.addEventListener('hashchange', () => {
    const hashGraph = loadFromHash();
    if (hashGraph) {
      stopSynthesizer();
      setGraph(hashGraph.graph, {
        name: hashGraph.name,
        sourceId: '',
        layout: 'auto',
        relayout: true,
        updateHash: false,
      });
    }
  });
}

function loadFromHash() {
  const hash = window.location.hash || '';
  const match = hash.match(/g6=([^&]+)/);
  if (!match) return null;
  try {
    const raw = decodeURIComponent(match[1]);
    const g = decodeGraph6(raw);
    return { graph: g, name: `graph6 (n=${g.n})` };
  } catch {
    return null;
  }
}

function init() {
  populateGroupedFamilySelect($('specimen-select'), 'petersen', true);
  populateGroupedFamilySelect($('builder-kind'), 'petersen', false);
  renderBuilderParams('petersen');
  renderFamiliesCatPills();
  renderFamiliesGrid();

  const canvasEl = $('graph-canvas');
  canvasCtrl = createGraphCanvas(canvasEl, {
    // The canvas has its own approximation, which is much faster for large graphs.
    computeSpectralEmbedding: (g) => (g.n > 100 ? null : spectralEmbedding(g)),
    getCanonicalCoords: (g) => (state.sourceId ? canonicalCoords(state.sourceId, g.n) : null),
    onHover: (v) => {
      const el = $('hover-readout');
      if (!el) return;
      if (v === null || v === undefined || !state.drawing) {
        el.hidden = true;
        return;
      }
      const deg = state.drawing.degrees[v];
      el.textContent = `v${v} · deg ${deg}`;
      el.hidden = false;
    },
    onSelect: (v) => {
      state.selectedVertex = v;
    },
    onToggleEdge: (u, v) => {
      if (!state.graph || u === v) return;
      toggleEdge(state.graph, u, v);
      const nextName = state.sourceId ? `${state.name} (edited)` : state.name;
      setGraph(state.graph, {
        name: nextName,
        sourceId: '',
        preservePositions: true,
        relayout: false,
        updateHash: true,
      });
    },
  });

  kindsView = createKindsView({ copyText, downloadBlob, showToast });
  combinationsView = createCombinationsView({
    openGraph6(graph6) {
      const g = decodeGraph6(graph6);
      stopSynthesizer();
      setView('inspect');
      setGraph(g, { name: `graph6 (n=${g.n})`, sourceId: '', relayout: true, layout: 'auto', updateHash: true });
    },
    openQuery(query) {
      setView('synthesize');
      $('query-input').value = query;
      readQuery();
    },
  });
  setupDialogs();
  bindEvents();
  updateBaseConstraintHint();
  filterProofs();

  const fromHash = loadFromHash();
  if (fromHash) {
    setLayoutButtonState('auto');
    setGraph(fromHash.graph, {
      name: fromHash.name,
      sourceId: '',
      layout: 'auto',
      relayout: true,
      updateHash: false,
    });
  } else {
    const petersen = buildFamily('petersen');
    setLayoutButtonState('canonical');
    setGraph(petersen, {
      name: 'Petersen',
      sourceId: 'petersen',
      layout: 'canonical',
      canonicalCoords: canonicalCoords('petersen', petersen.n),
      relayout: true,
      updateHash: false,
    });
  }
  startEngine();
}

if (document.readyState === 'loading') {
  document.addEventListener('DOMContentLoaded', init, { once: true });
} else {
  init();
}
