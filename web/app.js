/**
 * findagraph interactive web workbench controller (Phase 2).
 * Pure ES module, zero external dependencies.
 * Integrates: engine, canvas, spectrum, 121 properties, 69 families, and formula parser.
 */

import {
  MAX_JS_N,
  MAX_N,
  addEdge,
  cloneGraph,
  complement,
  computeBasicInvariants,
  computeInvariants,
  createGraph,
  createRng,
  createSynthesizer,
  decodeGraph6,
  edgeList,
  encodeGraph6,
  evaluateConstraints,
  hasEdge,
  removeEdge,
  spectralEmbedding,
  stepSynthesizer,
  toggleEdge,
  twoSwitch,
} from './engine.js';
import { createGraphCanvas } from './canvas.js';
import { renderDegreeChart, renderSpectrum } from './spectrum.js';
import { STRUCTURAL_CATALOG, evalStructuralAll } from './props_structural.js';
import { SPECTRAL_CHEM_CATALOG, evalSpectralChemAll } from './props_spectral_chem.js';
import { HARD_CATALOG, evalHardAll } from './props_hard.js';
import {
  FAMILY_CATEGORIES,
  GRAPH_FAMILIES,
  buildFamily,
  canonicalCoords,
  getFamily,
} from './families.js';
import {
  FORMULA_ALIASES,
  FORMULA_PRESETS,
  checkFormula,
  evalFormula,
  parseFormula,
} from './formula.js';
import {
  getWasmError,
  initWasm,
  isWasmReady,
  wasmCheckFeasibility,
} from './wasm_bridge.js';
import { cancelWasmSearch, runWasmSearch } from './synth_client.js';
import { SPECTRUM_JOBS, evaluateInBackground } from './props_client.js';

const $ = (id) => document.getElementById(id);

const ALL_PROPERTIES = [
  ...STRUCTURAL_CATALOG,
  ...SPECTRAL_CHEM_CATALOG,
  ...HARD_CATALOG,
];

const PROPERTY_MAP = new Map(ALL_PROPERTIES.map((p) => [p.id, p]));

/** Largest graph whose properties are all quick enough to compute on the page itself. */
const MAX_SYNC_N = 24;

/** Longest graph6 string that is put in the page's address or shown in full. */
const MAX_LINK_GRAPH6 = 100000;

const state = {
  graph: null,
  invariants: null,
  allProps: {},
  propStatus: {},           // job -> 'pending' | 'slow' | 'failed', for values not in allProps
  analysis: null,           // background evaluation of the current graph
  analysisRefresh: null,    // timer that batches updates of the panels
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
  activeFormulas: [],       // { id, src, ast, ok, value, penalty, error }
  activePropConstraints: [], // { uid, propId, label, kind, op, target }
  familyCategory: 'all',
  proofsModule: 'all',
  synth: {
    running: false,
    rafId: null,
    engineState: null,
    customState: null,
    lastRenderAt: 0,
  },
  uidCounter: 1,
  toastTimer: null,
};

let canvasCtrl = null;

/** Value cells of the rendered property rows, by property id. */
const propCells = new Map();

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

function fmtNum(val, digits = 3) {
  if (val === Infinity) return '∞';
  if (val === -Infinity) return '-∞';
  if (val === null || val === undefined || Number.isNaN(val)) return '—';
  if (typeof val === 'boolean') return val ? 'true' : 'false';
  if (typeof val === 'number') {
    if (Number.isInteger(val)) return String(val);
    const cleaned = Math.abs(val) < 1e-10 ? 0 : val;
    return cleaned.toFixed(digits).replace(/(\.\d+?)0+$/, '$1').replace(/\.0$/, '');
  }
  return String(val);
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

function evaluateAllProperties(g, inv = null) {
  const ctx = {};
  if (inv) {
    ctx.degrees = inv.degrees;
    ctx.m = inv.m;
    ctx.adjSpectrum = inv.adjacencySpectrum;
    ctx.lapSpectrum = inv.laplacianSpectrum;
    ctx.connected = inv.connected;
  }
  const s = evalStructuralAll(g, ctx);
  const sc = evalSpectralChemAll(g, ctx);
  const h = evalHardAll(g, ctx);
  return { ...s, ...sc, ...h };
}

/** Set the invariants that follow from an eigenvalue list of the current graph. */
function applySpectrum(inv, job, values) {
  if (job === SPECTRUM_JOBS.laplacian) {
    inv.laplacianSpectrum = values;
    inv.algebraicConnectivity = values[1] ?? 0;
    return;
  }
  inv.adjacencySpectrum = values;
  inv.spectralRadius = values[0] ?? 0;
  inv.spectralGap = values.length >= 2 ? values[0] - values[1] : 0;
  inv.graphEnergy = values.reduce((sum, x) => sum + Math.abs(x), 0);
  inv.estradaIndex = values.reduce((sum, x) => sum + Math.exp(x), 0);
}

/** Properties that are also shown as invariants, by the invariant's name. */
const INVARIANT_PROPS = { girth: 'girth', diameter: 'diameter', num_triangles: 'triangles' };

/** Compute what the panels show about `g`, in the background when it could take long. */
function analyzeGraph(g) {
  state.analysis?.cancel();
  state.analysis = null;
  clearTimeout(state.analysisRefresh);
  state.analysisRefresh = null;
  state.propStatus = {};
  if (g.n <= MAX_SYNC_N) {
    analyzeOnPage(g);
    return;
  }

  const inv = computeBasicInvariants(g);
  state.invariants = inv;
  state.allProps = {};
  const jobs = [
    'num_triangles',
    'girth',
    'diameter',
    ...Object.values(SPECTRUM_JOBS),
    ...ALL_PROPERTIES.map((p) => p.id).filter((id) => !(id in INVARIANT_PROPS)),
  ];
  for (const job of jobs) state.propStatus[job] = 'pending';

  state.analysis = evaluateInBackground(inv.graph6, jobs, {
    onResult(job, status, value) {
      if (status !== 'done') {
        state.propStatus[job] = status;
      } else {
        delete state.propStatus[job];
        if (Array.isArray(value)) {
          applySpectrum(inv, job, value);
        } else {
          state.allProps[job] = value;
          // The diameter of a disconnected graph is undefined as a property.
          if (job in INVARIANT_PROPS) inv[INVARIANT_PROPS[job]] = value ?? Infinity;
        }
      }
      state.analysisRefresh ??= setTimeout(refreshAnalysis, 100);
    },
    onUnavailable(error) {
      console.warn(`Background evaluation unavailable: ${error}`);
      state.analysis = null;
      if (g.n <= MAX_JS_N) {
        state.propStatus = {};
        analyzeOnPage(g);
      } else {
        for (const job of Object.keys(state.propStatus)) state.propStatus[job] = 'failed';
        showToast(needsWasmMessage(), 4000);
      }
      renderAllInspector();
    },
  });
}

function analyzeOnPage(g) {
  state.invariants = computeInvariants(g);
  state.allProps = evaluateAllProperties(g, state.invariants);
}

/** Show the values that have arrived since the last refresh. */
function refreshAnalysis() {
  state.analysisRefresh = null;
  renderSummary();
  for (const [id, cell] of propCells) renderPropValue(cell, id);
  if ($('props-cat-filter')?.value === 'failing') renderPropsRegistry();
  const editing = document.activeElement?.closest('#active-formulas-list, #active-constraints-list');
  if (!editing) updateCertificatePanel();
  if (state.activeTab === 'spectrum') renderActiveCharts();
}

const STATUS_TEXT = { pending: '…', slow: 'slow', failed: 'n/a' };

/** Text for the value of a job: its placeholder while there is none, else `format()`. */
function valueOrStatus(job, format) {
  return STATUS_TEXT[state.propStatus[job]] ?? format();
}

/** Whether `src` depends on a property that has no value yet. */
function formulaIsUnresolved(src) {
  return parseFormula(src).variables.some((v) => (FORMULA_ALIASES[v] ?? v) in state.propStatus);
}

function retryProperty(job) {
  if (!state.analysis) return;
  state.propStatus[job] = 'pending';
  state.analysis.retry(job);
  refreshAnalysis();
}

function getEccentricitiesForCanvas(inv) {
  if (!inv || !inv.n || !inv.connected) return null;
  // Already computed lazily via ctx if needed, or return undefined to let canvas fallback
  return undefined;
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
    const g6 = state.invariants?.graph6 || encodeGraph6(state.graph);
    copyText(g6, 'Copied graph6');
  });
  $('btn-g6-permalink')?.addEventListener('click', () => {
    const g6 = state.invariants?.graph6 || encodeGraph6(state.graph);
    copyPermalink(g6);
  });
  $('btn-dialog-svg')?.addEventListener('click', exportSVGFile);
  $('btn-dialog-png')?.addEventListener('click', exportPNGFile);
}

function prepareGraph6Dialog() {
  const input = $('g6-input');
  const err = $('g6-error');
  if (input && state.invariants) {
    const g6 = state.invariants.graph6;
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
  const valid = ['synthesize', 'inspect', 'families', 'proofs'].includes(view) ? view : 'synthesize';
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
  if (workbench) workbench.hidden = valid === 'proofs' || valid === 'families';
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
/*  Formula & 121-Property Constraint Builders                                */
/* -------------------------------------------------------------------------- */

function populateFormulaPresets() {
  const sel = $('formula-presets');
  if (!sel) return;
  sel.replaceChildren();
  const placeholder = document.createElement('option');
  placeholder.value = '';
  placeholder.textContent = 'Presets…';
  sel.appendChild(placeholder);

  for (const p of FORMULA_PRESETS) {
    const opt = document.createElement('option');
    opt.value = p.formula;
    opt.textContent = p.label;
    opt.title = p.description;
    sel.appendChild(opt);
  }
}

/** Parse `src` and check its property names and types. Adds `type` to the parser's result. */
function parseCheckedFormula(src) {
  const parsed = parseFormula(src);
  if (!parsed.ok) return parsed;
  return { ...parsed, ...checkFormula(parsed.ast, (id) => PROPERTY_MAP.get(id)?.kind) };
}

/** Like `parseCheckedFormula`, for a formula used as a constraint: a bare number is an error. */
function parseConstraintFormula(src) {
  const parsed = parseCheckedFormula(src);
  if (!parsed.ok || parsed.type === 'bool') return parsed;
  return { ...parsed, ok: false, error: `Compare it with something, e.g. ${src} >= 1` };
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
  const parsed = parseCheckedFormula(raw);
  if (!parsed.ok) {
    status.dataset.state = 'error';
    status.textContent = parsed.error || 'Parse error';
    return;
  }
  const ev = evalFormula(parsed.ast, state.allProps);
  if (!ev.ok && formulaIsUnresolved(raw)) {
    status.dataset.state = 'idle';
    status.textContent = 'Waiting for property values';
    return;
  }
  if (!ev.ok) {
    status.dataset.state = 'error';
    status.textContent = ev.error || 'Evaluation error';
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
  const parsed = parseConstraintFormula(raw);
  if (!parsed.ok) {
    updateFormulaStatus();
    showToast(parsed.error || 'Invalid formula', 2600);
    return;
  }
  state.activeFormulas.push({
    uid: state.uidCounter++,
    src: raw,
    ast: parsed.ast,
  });
  if (input) input.value = '';
  updateFormulaStatus();
  renderActiveFormulaPills();
  updateCertificatePanel();
  runLiveFeasibilityCheck();
}

function renderActiveFormulaPills() {
  const list = $('active-formulas-list');
  if (!list) return;
  list.replaceChildren();
  for (const f of state.activeFormulas) {
    const ev = evalFormula(f.ast, state.allProps);
    const ok = ev.ok && (ev.type === 'bool' ? Boolean(ev.value) : true);
    const pill = document.createElement('div');
    pill.className = 'active-pill active-pill-editable';
    const unresolved = !ev.ok && formulaIsUnresolved(f.src);
    pill.dataset.ok = unresolved ? 'unknown' : String(ok);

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
        const parsed = parseConstraintFormula(nextSrc);
        if (!parsed.ok) {
          showToast(parsed.error || 'Invalid formula', 2400);
          inp.focus();
          return;
        }
        f.src = nextSrc;
        f.ast = parsed.ast;
        f.editing = false;
        renderActiveFormulaPills();
        updateCertificatePanel();
        runLiveFeasibilityCheck();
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
    badge.textContent = unresolved ? '?' : !ev.ok ? 'ERR' : ev.type === 'bool' ? (ev.value ? 'PASS' : 'FAIL') : fmtNum(ev.value, 2);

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
      updateCertificatePanel();
      runLiveFeasibilityCheck();
    });

    controls.append(badge, editBtn, rm);
    head.append(txt, controls);
    pill.appendChild(head);
    list.appendChild(pill);
  }
}

function populatePropConstraintPicker() {
  const cat = $('prop-constraint-cat')?.value || 'all';
  const query = ($('prop-constraint-search')?.value || '').trim().toLowerCase();
  const picker = $('prop-constraint-picker');
  if (!picker) return;

  const prev = picker.value;
  picker.replaceChildren();

  const filtered = ALL_PROPERTIES.filter((p) => {
    if (cat !== 'all' && p.category !== cat) return false;
    if (query && !p.id.toLowerCase().includes(query) && !p.label.toLowerCase().includes(query)) return false;
    return true;
  });

  for (const p of filtered) {
    const opt = document.createElement('option');
    opt.value = p.id;
    opt.textContent = `${p.label} (${p.id})`;
    picker.appendChild(opt);
  }

  if (filtered.some((p) => p.id === prev)) {
    picker.value = prev;
  }
  syncPropConstraintOpUI();
}

function syncPropConstraintOpUI() {
  const picker = $('prop-constraint-picker');
  const opSel = $('prop-constraint-op');
  const valInput = $('prop-constraint-val');
  if (!picker || !opSel || !valInput) return;

  const meta = PROPERTY_MAP.get(picker.value);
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
    const curVal = state.allProps[meta.id];
    const propChanged = valInput.dataset.propId !== meta.id;
    if ((propChanged || valInput.value === '') && typeof curVal === 'number' && Number.isFinite(curVal)) {
      valInput.value = fmtNum(curVal, 2);
      valInput.dataset.propId = meta.id;
    }
  }
}

function evalPropConstraint(c, propsMap) {
  const actual = propsMap[c.propId];
  if (actual === undefined && c.propId in state.propStatus) {
    return { ok: null, actual: '?', penalty: 0 };
  }
  if (actual === null || actual === undefined || (typeof actual === 'number' && Number.isNaN(actual))) {
    return { ok: false, actual: '—', penalty: 100 };
  }
  if (c.kind === 'bool') {
    const want = c.op === 'true';
    const ok = Boolean(actual) === want;
    return { ok, actual: String(Boolean(actual)), penalty: ok ? 0 : 10 };
  }
  const num = Number(actual);
  const tgt = Number(c.target);
  if (!Number.isFinite(num) || !Number.isFinite(tgt)) {
    return { ok: false, actual: fmtNum(actual), penalty: 100 };
  }
  let ok = false;
  let penalty = 0;
  switch (c.op) {
    case '==': ok = Math.abs(num - tgt) < 1e-6; penalty = ok ? 0 : Math.abs(num - tgt) * 4; break;
    case '!=': ok = Math.abs(num - tgt) >= 1e-6; penalty = ok ? 0 : 1; break;
    case '<': ok = num < tgt - 1e-9; penalty = ok ? 0 : (num - tgt + 0.5) * 4; break;
    case '<=': ok = num <= tgt + 1e-6; penalty = ok ? 0 : (num - tgt) * 4; break;
    case '>': ok = num > tgt + 1e-9; penalty = ok ? 0 : (tgt - num + 0.5) * 4; break;
    case '>=': ok = num >= tgt - 1e-6; penalty = ok ? 0 : (tgt - num) * 4; break;
    default: ok = false; penalty = 10;
  }
  return { ok, actual: fmtNum(num, 3), penalty };
}

function addActivePropConstraint(propIdOverride = null) {
  const picker = $('prop-constraint-picker');
  const opSel = $('prop-constraint-op');
  const valInput = $('prop-constraint-val');
  const propId = propIdOverride || picker?.value;
  if (!propId) return;
  const meta = PROPERTY_MAP.get(propId);
  if (!meta) return;

  if (propIdOverride !== null && state.allProps[propId] === undefined) {
    showToast(`${propId} has no value yet`, 2200);
    return;
  }

  let op = propIdOverride !== null
    ? (meta.kind === 'bool' ? (state.allProps[propId] ? 'true' : 'false') : '==')
    : (opSel?.value || (meta.kind === 'bool' ? 'true' : '=='));
  let target = undefined;
  if (meta.kind === 'bool') {
    if (op !== 'true' && op !== 'false') {
      op = state.allProps[propId] ? 'true' : 'false';
    }
  } else {
    if (op === 'true' || op === 'false') op = '==';
    const raw = propIdOverride !== null ? state.allProps[propId] : Number(valInput?.value);
    if (!Number.isFinite(Number(raw))) {
      showToast('Enter a numeric threshold value', 2200);
      return;
    }
    target = Number(raw);
  }

  state.activePropConstraints.push({
    uid: state.uidCounter++,
    propId: meta.id,
    label: meta.label,
    kind: meta.kind,
    op,
    target,
  });
  renderActivePropConstraintPills();
  updateCertificatePanel();
  runLiveFeasibilityCheck();
  if (propIdOverride !== null) {
    showToast(`Constrained ${meta.id}`);
  }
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
    const res = evalPropConstraint(c, state.allProps);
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
      updateCertificatePanel();
      runLiveFeasibilityCheck();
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
      updateCertificatePanel();
      runLiveFeasibilityCheck();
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
        updateCertificatePanel();
        runLiveFeasibilityCheck();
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

function readOptionalNum(id) {
  const el = $(id);
  if (!el) return undefined;
  const raw = el.value.trim();
  if (raw === '') return undefined;
  const n = Number(raw);
  return Number.isFinite(n) ? n : undefined;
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
    tempStart: Math.max(0.01, readOptionalNum('solver-temp-start') ?? 2.0),
    tempEnd: Math.max(0.0001, readOptionalNum('solver-temp-end') ?? 0.02),
    cooling: Math.min(0.99999, Math.max(0.8, readOptionalNum('solver-cooling') ?? 0.998)),
    targetEnergy: Math.max(0, readOptionalNum('solver-target-energy') ?? 0),
    seed: readOptionalInt('solver-seed') ?? 42,
    move2Switch: Math.max(0, readOptionalNum('solver-move-2switch') ?? 1),
    moveFlip: Math.max(0, readOptionalNum('solver-move-flip') ?? 1),
    moveRelocate: Math.max(0, readOptionalNum('solver-move-relocate') ?? 1),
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

function computeCombinedPenalty(g, baseSpec) {
  const baseEv = evaluateConstraints(g, baseSpec);
  let total = baseEv.energy;
  let allOk = baseEv.satisfied;

  if (state.activeFormulas.length > 0 || state.activePropConstraints.length > 0) {
    const props = evaluateAllProperties(g);
    for (const f of state.activeFormulas) {
      const ev = evalFormula(f.ast, props);
      if (!ev.ok) {
        total += 100;
        allOk = false;
      } else if (ev.type === 'bool') {
        if (!ev.value) allOk = false;
        total += ev.penalty;
      }
    }
    for (const c of state.activePropConstraints) {
      const res = evalPropConstraint(c, props);
      if (!res.ok) allOk = false;
      total += res.penalty;
    }
  }
  return { energy: total, satisfied: allOk };
}

function stopSynthesizer(markStopped = false) {
  if (state.synth.rafId !== null) {
    cancelAnimationFrame(state.synth.rafId);
    state.synth.rafId = null;
  }
  if (cancelWasmSearch()) {
    // The WASM solver reports nothing until it finishes, so the current graph stays.
    setSynthStatus('idle', 'Stopped', 0, null, null);
  }
  const wasRunning = state.synth.running;
  state.synth.running = false;

  const runBtn = $('btn-synth-run');
  const stopBtn = $('btn-synth-stop');
  if (runBtn) runBtn.disabled = false;
  if (stopBtn) stopBtn.disabled = true;

  if (markStopped && wasRunning) {
    const es = state.synth.engineState || state.synth.customState;
    if (es) {
      const bestG = es.bestGraph || es.graph;
      setSynthStatus('idle', 'Stopped', es.steps, es.energy, es.bestEnergy);
      if (bestG) {
        setGraph(bestG, {
          name: `Synthesized (n=${bestG.n}, E=${fmtNum(es.bestEnergy, 2)})`,
          sourceId: '',
          relayout: true,
          layout: 'auto',
          updateHash: true,
        });
      }
    }
  }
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

function needsWasmMessage() {
  return `Graphs with more than ${MAX_JS_N} vertices need the WASM engine, which did not load`;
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

function updateEngineBadge() {
  const badge = $('engine-badge');
  if (!badge) return;
  if (isWasmReady()) {
    badge.dataset.engine = 'wasm';
    badge.textContent = 'WASM';
    badge.title = 'Running optimized Rust findagraph.wasm engine';
  } else {
    badge.dataset.engine = 'js';
    badge.textContent = 'JS';
    const err = getWasmError();
    badge.title = err ? `Fallback JS engine (${err})` : 'Pure JS engine';
  }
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
    ...state.activeFormulas.map((f) => f.src),
    ...state.activePropConstraints.map(propConstraintToFormula),
  ];
  return {
    n: spec.n,
    regular: spec.regular ? spec.k : null,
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
  state.synth.engineState = null;
  state.synth.customState = null;
  state.synth.running = true;
  $('btn-synth-run') && ($('btn-synth-run').disabled = true);
  $('btn-synth-stop') && ($('btn-synth-stop').disabled = false);
  setSynthStatus('running', 'Solving (Rust WASM)…', 0, null, null);

  let outcome;
  try {
    outcome = await runWasmSearch(buildWasmSynthRequest(spec, cfg));
  } catch (ex) {
    outcome = { res: { ok: false, error: ex instanceof Error ? ex.message : String(ex) }, elapsedMs: 0 };
  }
  if (!outcome) return; // Stopped, reset, or replaced by a newer search.
  stopSynthesizer(false);
  const { res, elapsedMs } = outcome;

  if (!res || !res.ok) {
    const msg = res?.error || 'WASM solver error';
    runLiveFeasibilityCheck();
    setSynthStatus('error', msg, 0, null, null);
    showToast(msg, 3200);
    return;
  }

  if (res.unsat) {
    const msLabel = elapsedMs < 1 ? `${elapsedMs.toFixed(2)} ms` : `${elapsedMs.toFixed(1)} ms`;
    renderUnsatProofCard(res);
    setSynthStatus('unsat', `Proven impossible (WASM · ${msLabel})`, 0, null, null);
    showToast(`Mathematically impossible (${msLabel}) — see proof card`, 3200);
    return;
  }

  runLiveFeasibilityCheck();
  try {
    const g = decodeGraph6(res.graph6);
    const msLabel = elapsedMs < 10 ? `${elapsedMs.toFixed(1)} ms` : `${Math.round(elapsedMs)} ms`;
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
  stopSynthesizer(false);
  const spec = readConstraintsFromForm();
  const cfg = readSolverSettings();
  const hasCustom = state.activeFormulas.length > 0 || state.activePropConstraints.length > 0;

  // Both engines would otherwise work on a different size than the one asked for.
  if (spec.n > MAX_N) {
    const msg = tooLargeMessage(spec.n);
    renderUnsatProofCard(null);
    setSynthStatus('error', msg, 0, null, null);
    showToast(msg, 3200);
    return;
  }

  // Prefer the real optimized Rust WASM engine whenever loaded.
  if (isWasmReady()) {
    startWasmSynthesizer(spec, cfg);
    return;
  }

  if (spec.n > MAX_JS_N) {
    setSynthStatus('error', needsWasmMessage(), 0, null, null);
    showToast(needsWasmMessage(), 3200);
    return;
  }

  if (!hasCustom) {
    // Fast native engine synthesizer
    let engineState;
    try {
      engineState = createSynthesizer({ ...spec, maxSteps: cfg.budget, seed: cfg.seed });
    } catch (ex) {
      const msg = ex instanceof Error ? ex.message : String(ex);
      setSynthStatus('error', msg, 0, null, null);
      showToast(msg, 3000);
      return;
    }

    state.synth.engineState = engineState;
    state.synth.customState = null;
    state.synth.running = true;
    state.synth.lastRenderAt = 0;

    $('btn-synth-run') && ($('btn-synth-run').disabled = true);
    $('btn-synth-stop') && ($('btn-synth-stop').disabled = false);
    setSynthStatus('running', 'Searching…', 0, engineState.energy, engineState.bestEnergy);

    const tick = (now) => {
      if (!state.synth.running) return;
      const remaining = cfg.budget - state.synth.engineState.steps;
      const batch = Math.max(1, Math.min(250, remaining));
      const res = stepSynthesizer(state.synth.engineState, batch);

      if (res.satisfied || res.energy <= cfg.targetEnergy) {
        setSynthStatus('solved', 'Witness found', res.steps, res.energy, res.bestEnergy);
        setGraph(res.graph, { name: `Witness (n=${res.graph.n})`, sourceId: '', relayout: true, layout: 'auto', updateHash: true });
        stopSynthesizer(false);
        showToast(`Witness found in ${res.steps} steps`);
        return;
      }

      setSynthStatus('running', 'Searching…', res.steps, res.energy, res.bestEnergy);
      if (now - state.synth.lastRenderAt > 280) {
        state.synth.lastRenderAt = now;
        setGraph(res.graph, {
          name: `Candidate (E=${fmtNum(res.bestEnergy, 2)})`,
          sourceId: '',
          preservePositions: state.graph && state.graph.n === res.graph.n,
          relayout: !state.graph || state.graph.n !== res.graph.n,
          updateHash: false,
        });
      }

      if (res.done || res.steps >= cfg.budget) {
        setSynthStatus('unsat', 'Limit reached', res.steps, res.energy, res.bestEnergy);
        setGraph(res.graph, { name: `Best candidate (E=${fmtNum(res.bestEnergy, 2)})`, sourceId: '', relayout: true, layout: 'auto', updateHash: true });
        stopSynthesizer(false);
        showToast('Iteration limit reached — showing best candidate', 2600);
        return;
      }
      state.synth.rafId = requestAnimationFrame(tick);
    };

    state.synth.rafId = requestAnimationFrame(tick);
    return;
  }

  // Custom SA loop combining base constraints + active formulas + active 121-property constraints
  let seedGraph;
  try {
    const init = createSynthesizer({ ...spec, maxSteps: 100, seed: cfg.seed });
    seedGraph = cloneGraph(init.graph);
  } catch (ex) {
    const msg = ex instanceof Error ? ex.message : String(ex);
    setSynthStatus('error', msg, 0, null, null);
    showToast(msg, 3000);
    return;
  }

  const rng = createRng(cfg.seed);
  const initScore = computeCombinedPenalty(seedGraph, spec);
  const fixedRegular = Boolean(spec.regular);
  const fixedEdges = spec.edges !== undefined;

  state.synth.engineState = null;
  state.synth.customState = {
    graph: seedGraph,
    bestGraph: cloneGraph(seedGraph),
    energy: initScore.energy,
    bestEnergy: initScore.energy,
    steps: 0,
    temp: cfg.tempStart,
  };
  state.synth.running = true;
  state.synth.lastRenderAt = 0;

  $('btn-synth-run') && ($('btn-synth-run').disabled = true);
  $('btn-synth-stop') && ($('btn-synth-stop').disabled = false);
  setSynthStatus('running', 'Searching (formula/props)…', 0, initScore.energy, initScore.energy);

  const w2 = cfg.move2Switch;
  const wf = fixedRegular || fixedEdges ? 0 : cfg.moveFlip;
  const wr = fixedRegular ? 0 : cfg.moveRelocate;
  const wSum = Math.max(1e-9, w2 + wf + wr);

  const applyRandomMove = (g) => {
    const n = g.n;
    if (n < 2) return () => {};
    const r = rng.next() * wSum;
    if (r < w2 && n >= 4) {
      const edges = edgeList(g);
      if (edges.length >= 2) {
        for (let t = 0; t < 16; t++) {
          const [u, v] = edges[Math.floor(rng.next() * edges.length)];
          const [x, y] = edges[Math.floor(rng.next() * edges.length)];
          if (u !== x && u !== y && v !== x && v !== y) {
            if (!hasEdge(g, u, y) && !hasEdge(g, x, v)) {
              twoSwitch(g, u, v, x, y);
              return () => twoSwitch(g, u, y, x, v);
            }
            if (!hasEdge(g, u, x) && !hasEdge(g, v, y)) {
              twoSwitch(g, u, v, y, x);
              return () => twoSwitch(g, u, x, y, v);
            }
          }
        }
      }
    }
    if (r < w2 + wr) {
      const edges = edgeList(g);
      if (edges.length > 0) {
        const [u, v] = edges[Math.floor(rng.next() * edges.length)];
        const a = Math.floor(rng.next() * n);
        const b = Math.floor(rng.next() * n);
        if (a !== b && !hasEdge(g, a, b)) {
          removeEdge(g, u, v);
          addEdge(g, a, b);
          return () => {
            removeEdge(g, a, b);
            addEdge(g, u, v);
          };
        }
      }
    }
    if (!fixedRegular && !fixedEdges) {
      const u = Math.floor(rng.next() * n);
      const v = Math.floor(rng.next() * n);
      if (u !== v) {
        toggleEdge(g, u, v);
        return () => toggleEdge(g, u, v);
      }
    }
    return () => {};
  };

  const tickCustom = (now) => {
    if (!state.synth.running) return;
    const cs = state.synth.customState;
    const batch = Math.min(20, cfg.budget - cs.steps);

    for (let i = 0; i < batch; i++) {
      if (cs.bestEnergy <= cfg.targetEnergy) break;
      const undo = applyRandomMove(cs.graph);
      const next = computeCombinedPenalty(cs.graph, spec);
      const delta = next.energy - cs.energy;
      if (delta <= 0 || rng.next() < Math.exp(-delta / Math.max(cfg.tempEnd, cs.temp))) {
        cs.energy = next.energy;
        if (next.energy < cs.bestEnergy || next.satisfied) {
          cs.bestEnergy = next.energy;
          cs.bestGraph = cloneGraph(cs.graph);
        }
        if (next.satisfied) {
          cs.steps++;
          setSynthStatus('solved', 'Witness found', cs.steps, cs.energy, cs.bestEnergy);
          setGraph(cs.bestGraph, { name: `Witness (n=${cs.bestGraph.n})`, sourceId: '', relayout: true, layout: 'auto', updateHash: true });
          stopSynthesizer(false);
          showToast(`Witness found in ${cs.steps} steps`);
          return;
        }
      } else {
        undo();
      }
      cs.steps++;
      cs.temp = Math.max(cfg.tempEnd, cs.temp * cfg.cooling);
    }

    setSynthStatus('running', 'Searching (formula/props)…', cs.steps, cs.energy, cs.bestEnergy);
    if (now - state.synth.lastRenderAt > 350) {
      state.synth.lastRenderAt = now;
      setGraph(cs.bestGraph, {
        name: `Candidate (E=${fmtNum(cs.bestEnergy, 2)})`,
        sourceId: '',
        preservePositions: state.graph && state.graph.n === cs.bestGraph.n,
        relayout: !state.graph || state.graph.n !== cs.bestGraph.n,
        updateHash: false,
      });
    }

    if (cs.steps >= cfg.budget || cs.bestEnergy <= cfg.targetEnergy) {
      const ok = cs.bestEnergy <= cfg.targetEnergy;
      setSynthStatus(ok ? 'solved' : 'unsat', ok ? 'Target reached' : 'Limit reached', cs.steps, cs.energy, cs.bestEnergy);
      setGraph(cs.bestGraph, { name: `Best candidate (E=${fmtNum(cs.bestEnergy, 2)})`, sourceId: '', relayout: true, layout: 'auto', updateHash: true });
      stopSynthesizer(false);
      showToast(ok ? `Witness found in ${cs.steps} steps` : 'Iteration limit reached — showing best candidate', 2600);
      return;
    }

    state.synth.rafId = requestAnimationFrame(tickCustom);
  };

  state.synth.rafId = requestAnimationFrame(tickCustom);
}

function resetConstraints() {
  stopSynthesizer(false);
  $('c-n').value = '10';
  $('c-regular').checked = true;
  $('c-k').value = '3';
  $('c-k').disabled = false;
  $('c-use-edges').checked = false;
  $('c-edges').value = '15';
  $('c-edges').disabled = true;
  $('c-connected').checked = true;
  $('c-bridgeless').checked = true;
  $('c-triangle-free').checked = true;
  $('c-bipartite').checked = false;
  $('c-girth-min').value = '5';
  $('c-diam-max').value = '2';
  $('c-diam-eq').value = '';
  $('c-min-deg').value = '';
  $('c-max-deg').value = '';
  if ($('c-max-steps')) $('c-max-steps').value = '6000';
  if ($('solver-budget')) $('solver-budget').value = '6000';
  if ($('solver-restarts')) $('solver-restarts').value = '1';
  if ($('solver-temp-start')) $('solver-temp-start').value = '2.0';
  if ($('solver-temp-end')) $('solver-temp-end').value = '0.02';
  if ($('solver-cooling')) $('solver-cooling').value = '0.998';
  if ($('solver-target-energy')) $('solver-target-energy').value = '0';
  if ($('solver-seed')) $('solver-seed').value = '42';
  if ($('solver-move-2switch')) $('solver-move-2switch').value = '1';
  if ($('solver-move-flip')) $('solver-move-flip').value = '1';
  if ($('solver-move-relocate')) $('solver-move-relocate').value = '1';
  if ($('formula-presets')) $('formula-presets').value = '';
  if ($('formula-input')) $('formula-input').value = '';
  if ($('prop-constraint-search')) $('prop-constraint-search').value = '';
  if ($('prop-constraint-val')) $('prop-constraint-val').value = '';
  state.activeFormulas = [];
  state.activePropConstraints = [];
  populatePropConstraintPicker();
  setSynthStatus('idle', 'Idle', 0, null, null);
  loadFamily('petersen', null, false);
  runLiveFeasibilityCheck();
}

/* -------------------------------------------------------------------------- */
/*  69-Family Atlas & Grouped Selects                                         */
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
    stopSynthesizer(false);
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
/*  Core Graph Update & 121-Property Inspector Rendering                      */
/* -------------------------------------------------------------------------- */

function setGraph(g, opts = {}) {
  state.graph = g;
  analyzeGraph(g);
  if (opts.name !== undefined) state.name = opts.name;
  if (opts.sourceId !== undefined) state.sourceId = opts.sourceId;
  if (opts.layout) state.layout = opts.layout;

  if (opts.updateHash !== false) {
    syncUrlHash(state.invariants.graph6);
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
    bridges: state.invariants.bridges,
    coloring: state.invariants.colorClasses || state.invariants.bipartition,
    invariants: state.invariants,
    degrees: state.invariants.degrees,
    eccentricities: getEccentricitiesForCanvas(state.invariants),
    showLabels: state.overlays.labels,
    showBridges: state.overlays.bridges,
    showBipartite: state.overlays.bipartite,
    showGrid: state.overlays.showGrid,
    nodeSize: state.overlays.nodeSize,
    nodeColor: state.overlays.nodeColor,
    edgeStyle: state.overlays.edgeStyle,
    mode: state.editMode ? 'edit' : 'view',
  });

  renderAllInspector();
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

function updateCertificatePanel() {
  const list = $('certificate-list');
  const summary = $('cert-summary');
  const badge = $('inspector-badge');
  if (!state.graph) return;

  const spec = readConstraintsFromForm();
  const rows = [];

  try {
    const ev = evaluateConstraints(state.graph, spec, state.invariants);
    for (const chk of ev.checks) {
      rows.push({ label: `${chk.label} (actual ${chk.actual})`, ok: chk.ok });
    }
  } catch {
    // ignore invalid base spec
  }

  for (const f of state.activeFormulas) {
    const ev = evalFormula(f.ast, state.allProps);
    const ok = ev.ok && (ev.type === 'bool' ? Boolean(ev.value) : true);
    rows.push({
      label: `formula: ${f.src}`,
      ok: !ev.ok && formulaIsUnresolved(f.src) ? null : ok,
    });
  }

  for (const c of state.activePropConstraints) {
    const res = evalPropConstraint(c, state.allProps);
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
}

/** Fill a property's value cell, with a way to continue if it ran out of time. */
function renderPropValue(cell, id) {
  const val = state.allProps[id];
  if (state.propStatus[id] === 'slow') {
    if (cell.querySelector('button')) return;
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'prop-retry-btn';
    btn.textContent = 'slow ↻';
    btn.title = 'Stopped after 3 seconds. Click to compute it without a time limit.';
    btn.setAttribute('aria-label', `Compute ${id} without a time limit`);
    btn.addEventListener('click', () => retryProperty(id));
    cell.replaceChildren(btn);
    return;
  }
  cell.textContent = valueOrStatus(id, () => fmtNum(val, 4));
  cell.title = state.propStatus[id] === 'failed'
    ? 'Needs more memory than the browser allows. The command line may still compute it.'
    : '';
  if (typeof val === 'boolean') cell.dataset.bool = String(val);
}

function renderPropsRegistry() {
  const container = $('props-registry-container');
  const countEl = $('props-count');
  if (!container) return;

  const query = ($('props-search')?.value || '').trim().toLowerCase();
  const cat = $('props-cat-filter')?.value || 'all';

  // Determine which properties currently fail an active constraint
  const failingIds = new Set();
  for (const c of state.activePropConstraints) {
    if (evalPropConstraint(c, state.allProps).ok === false) failingIds.add(c.propId);
  }

  const filtered = ALL_PROPERTIES.filter((p) => {
    if (cat === 'failing') {
      if (!failingIds.has(p.id)) return false;
    } else if (cat !== 'all' && p.category !== cat) {
      return false;
    }
    if (query) {
      const hay = `${p.id} ${p.label} ${p.group} ${p.desc}`.toLowerCase();
      if (!hay.includes(query)) return false;
    }
    return true;
  });

  if (countEl) {
    countEl.textContent = `${filtered.length} / ${ALL_PROPERTIES.length}`;
  }

  // Group by `group` preserving catalog order
  const groups = new Map();
  for (const p of filtered) {
    if (!groups.has(p.group)) groups.set(p.group, []);
    groups.get(p.group).push(p);
  }

  container.replaceChildren();
  propCells.clear();
  let groupIdx = 0;
  for (const [groupName, items] of groups.entries()) {
    const details = document.createElement('details');
    details.className = 'prop-group';
    if (query || cat === 'failing' || groupIdx < 2) {
      details.open = true;
    }
    groupIdx++;

    const summary = document.createElement('summary');
    summary.className = 'prop-group-summary';
    const titleSpan = document.createElement('span');
    titleSpan.textContent = groupName;
    const cntSpan = document.createElement('span');
    cntSpan.className = 'prop-group-count';
    cntSpan.textContent = String(items.length);
    summary.append(titleSpan, cntSpan);

    const rowsWrap = document.createElement('div');
    rowsWrap.className = 'prop-rows';

    for (const p of items) {
      const row = document.createElement('div');
      row.className = 'prop-row';

      const lbl = document.createElement('span');
      lbl.className = 'prop-row-label';
      lbl.textContent = p.label;
      lbl.title = `${p.id} — ${p.desc}`;

      const valEl = document.createElement('span');
      valEl.className = 'prop-row-val';
      renderPropValue(valEl, p.id);
      propCells.set(p.id, valEl);
      if (failingIds.has(p.id)) {
        valEl.dataset.fail = 'true';
      }

      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'prop-constrain-btn';
      btn.title = `Constrain ${p.id}`;
      btn.setAttribute('aria-label', `Add constraint on ${p.label}`);
      btn.textContent = '+';
      btn.addEventListener('click', () => addActivePropConstraint(p.id));

      row.append(lbl, valEl, btn);
      rowsWrap.appendChild(row);
    }

    details.append(summary, rowsWrap);
    container.appendChild(details);
  }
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
  const inv = state.invariants;
  if (!inv) return;

  const job = SPECTRUM_JOBS[state.spectrumMode];
  const vals = (state.spectrumMode === 'laplacian' ? inv.laplacianSpectrum : inv.adjacencySpectrum) ?? [];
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
    renderDegreeChart(degEl, inv.degrees);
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

/** Update the title and the short lists of invariants. */
function renderSummary() {
  const inv = state.invariants;
  if (!inv) return;

  const titleEl = $('graph-title');
  if (titleEl) titleEl.textContent = state.name;
  const metaEl = $('graph-meta');
  if (metaEl) {
    const drawn = canvasCtrl?.getState().m ?? inv.m;
    const parts = [`n=${inv.n}`, drawn < inv.m ? `m=${inv.m} (${drawn} drawn)` : `m=${inv.m}`];
    if (inv.regular) parts.push(`${inv.regularity}-regular`);
    if (Number.isFinite(inv.girth)) parts.push(`g=${inv.girth}`);
    if (Number.isFinite(inv.diameter)) parts.push(`diam=${inv.diameter}`);
    metaEl.textContent = parts.join(' · ');
  }

  const inspName = $('inspector-name');
  if (inspName) inspName.textContent = state.name;
  const g6Short = $('inspector-g6-short');
  if (g6Short) g6Short.textContent = inv.graph6.length > 16 ? `${inv.graph6.slice(0, 15)}…` : inv.graph6;
  const g6Pre = $('inspector-g6');
  if (g6Pre) {
    g6Pre.textContent = inv.graph6.length > MAX_LINK_GRAPH6
      ? `${inv.graph6.slice(0, 200)}… (${inv.graph6.length} characters, use Copy for all)`
      : inv.graph6;
  }

  const prop = (id, val) => valueOrStatus(id, () => fmtNum(val));
  const adj = (val, digits) => valueOrStatus(SPECTRUM_JOBS.adjacency, () => fmtNum(val, digits));
  const lap = (val, digits) => valueOrStatus(SPECTRUM_JOBS.laplacian, () => fmtNum(val, digits));

  // Compact top summary KV
  renderKV($('invariants-list'), [
    ['n / m', `${inv.n} / ${inv.m}`],
    ['δ / Δ', `${inv.delta} / ${inv.Delta}`],
    ['Girth / Diam', `${prop('girth', inv.girth)} / ${prop('diameter', inv.diameter)}`],
    ['ω / α / χ', ['clique_number', 'independence_number', 'chromatic_number']
      .map((id) => prop(id, state.allProps[id])).join(' / ')],
    ['ρ / Gap / λ₂', `${adj(inv.spectralRadius, 2)} / ${adj(inv.spectralGap, 2)} / ${lap(inv.algebraicConnectivity, 2)}`],
    ['Energy E(G)', adj(inv.graphEnergy, 3)],
  ]);

  renderKV($('spectral-metrics-list'), [
    ['Radius ρ(A)', adj(inv.spectralRadius, 4)],
    ['Spectral gap', adj(inv.spectralGap, 4)],
    ['Alg. conn. λ₂', lap(inv.algebraicConnectivity, 4)],
    ['Energy E(G)', adj(inv.graphEnergy, 4)],
    ['Estrada EE(G)', adj(inv.estradaIndex, 2)],
  ]);

  const degSeqEl = $('degree-sequence');
  if (degSeqEl) degSeqEl.textContent = formatDegreeSequence(inv.degreeSequence);
  renderKV($('degree-summary'), [
    ['Min δ', String(inv.delta)],
    ['Max Δ', String(inv.Delta)],
    ['Mean', fmtNum(inv.avgDegree, 3)],
    ['Regular', inv.regular ? `${inv.regularity}-reg` : 'No'],
  ]);
}

function renderAllInspector() {
  if (!state.invariants) return;
  renderSummary();
  updateCertificatePanel();
  renderPropsRegistry();
  renderAdjacencyMatrix();
  if (state.activeTab === 'spectrum' || state.activeTab === 'degree') {
    renderActiveCharts();
  }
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
    bridges: state.invariants?.bridges,
    coloring: state.invariants?.colorClasses || state.invariants?.bipartition,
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

  // Topbar specimen picker (69 families)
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
  $('btn-complement')?.addEventListener('click', () => {
    if (!state.graph) return;
    stopSynthesizer(false);
    setGraph(complement(state.graph), {
      name: `Complement of ${state.name}`,
      sourceId: '',
      preservePositions: true,
      updateHash: true,
    });
  });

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

  // Formula bar
  $('formula-presets')?.addEventListener('change', (e) => {
    if (!e.target.value) return;
    const input = $('formula-input');
    if (input) input.value = e.target.value;
    updateFormulaStatus();
  });
  $('formula-input')?.addEventListener('input', updateFormulaStatus);
  $('formula-input')?.addEventListener('keydown', (e) => {
    if ((e.metaKey || e.ctrlKey) && e.key === 'Enter') {
      e.preventDefault();
      addActiveFormula();
    }
  });
  $('btn-add-formula')?.addEventListener('click', addActiveFormula);

  // 121-property constraint builder
  $('prop-constraint-cat')?.addEventListener('change', populatePropConstraintPicker);
  $('prop-constraint-search')?.addEventListener('input', populatePropConstraintPicker);
  $('prop-constraint-picker')?.addEventListener('change', syncPropConstraintOpUI);
  $('prop-constraint-op')?.addEventListener('change', () => {
    const valInput = $('prop-constraint-val');
    if (valInput) {
      const op = $('prop-constraint-op')?.value;
      valInput.disabled = op === 'true' || op === 'false';
    }
  });
  $('btn-add-constraint')?.addEventListener('click', () => addActivePropConstraint(null));

  // Base synthesizer form
  const stepN = (delta) => {
    const nEl = $('c-n');
    if (!nEl) return;
    const cur = readOptionalInt('c-n') ?? 10;
    const next = Math.max(2, Math.min(MAX_N, cur + delta));
    nEl.value = String(next);
    updateBaseConstraintHint();
    updateCertificatePanel();
    runLiveFeasibilityCheck();
  };
  $('c-n-dec')?.addEventListener('click', () => stepN(-1));
  $('c-n-inc')?.addEventListener('click', () => stepN(1));

  $('c-regular')?.addEventListener('change', (e) => {
    const kEl = $('c-k');
    if (kEl) kEl.disabled = !e.target.checked;
    updateBaseConstraintHint();
    updateCertificatePanel();
    runLiveFeasibilityCheck();
  });
  $('c-use-edges')?.addEventListener('change', (e) => {
    const mEl = $('c-edges');
    if (mEl) mEl.disabled = !e.target.checked;
    updateBaseConstraintHint();
    updateCertificatePanel();
    runLiveFeasibilityCheck();
  });
  $('synth-form')?.addEventListener('input', (e) => {
    const t = e.target;
    if (t instanceof HTMLElement && t.closest('.active-pill')) {
      return;
    }
    updateBaseConstraintHint();
    updateCertificatePanel();
    runLiveFeasibilityCheck();
  });
  $('synth-form')?.addEventListener('change', (e) => {
    const t = e.target;
    if (t instanceof HTMLElement && t.closest('.active-pill')) {
      runLiveFeasibilityCheck();
      return;
    }
    runLiveFeasibilityCheck();
  });
  $('unsat-lean-link')?.addEventListener('click', () => setView('proofs'));
  $('synth-form')?.addEventListener('submit', (e) => {
    e.preventDefault();
    startSynthesizer();
  });
  $('btn-synth-stop')?.addEventListener('click', () => stopSynthesizer(true));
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
    stopSynthesizer(false);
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

  // 121-property inspector filter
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
    if (state.invariants) copyText(state.invariants.graph6, 'Copied graph6');
  });
  $('btn-copy-g6')?.addEventListener('click', () => {
    if (state.invariants) copyText(state.invariants.graph6, 'Copied graph6');
  });
  $('btn-copy-link')?.addEventListener('click', () => {
    if (!state.invariants) return;
    copyPermalink(state.invariants.graph6);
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
    if ((state.activeView === 'synthesize' || state.activeView === 'inspect') &&
      (state.activeTab === 'spectrum' || state.activeTab === 'degree')) {
      renderActiveCharts();
    }
  });

  window.addEventListener('hashchange', () => {
    const hashGraph = loadFromHash();
    if (hashGraph) {
      stopSynthesizer(false);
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
  populateFormulaPresets();
  populatePropConstraintPicker();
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
      if (v === null || v === undefined || !state.invariants) {
        el.hidden = true;
        return;
      }
      const deg = state.invariants.degrees[v];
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

  setupDialogs();
  bindEvents();
  updateBaseConstraintHint();
  updateEngineBadge();
  initWasm().then(() => {
    updateEngineBadge();
    runLiveFeasibilityCheck();
  });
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
}

if (document.readyState === 'loading') {
  document.addEventListener('DOMContentLoaded', init, { once: true });
} else {
  init();
}
