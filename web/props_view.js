/**
 * The list of properties with their values, for any kind of graph. A property is an entry of
 * `wasmListProperties`, with its current name, which includes the chosen arguments, in `name`.
 */

import { valueText } from './format.js';
import { wasmCheckFormula } from './wasm_bridge.js';

/** The engine's list with a `name` for each property. */
export function withNames(properties) {
  return properties.map((p) => ({ ...p, name: p.id }));
}

/**
 * Canonical name of a property with the given arguments, applied to a construction such as
 * `line` if one is given. Returns `{ ok, name, error }`.
 */
export function applyProperty(kind, p, values, construction = '') {
  const parts = [...(construction ? [`${construction}(G)`] : []), ...values.map((v) => v.trim())];
  if (parts.length === 0) return { ok: true, name: p.id };
  const res = wasmCheckFormula(kind, `${p.base}(${parts.join(',')})`);
  return res.ok ? { ok: true, name: res.properties[0] } : res;
}

const ARG_HINTS = {
  whole: (a) => `Whole number from ${a.min} to ${a.max}`,
  real: (a) => `Number from ${a.min} to ${a.max}`,
  graph: () => 'A graph such as C5, K4, P3, K3_3 or Petersen',
};

/**
 * Fields for the arguments of a property. `onChange(values)` is called when one changes and returns
 * an error to show, if any.
 */
export function argumentFields(p, values, onChange) {
  const wrap = document.createElement('div');
  wrap.className = 'prop-args';
  const current = [...values];
  const error = document.createElement('span');
  error.className = 'prop-args-error';
  error.setAttribute('role', 'alert');
  p.args.forEach((arg, i) => {
    const label = document.createElement('label');
    const input = document.createElement('input');
    input.className = 'prop-arg-input';
    input.type = 'text';
    if (arg.type !== 'graph') input.inputMode = arg.min < 0 ? 'text' : arg.type === 'real' ? 'decimal' : 'numeric';
    input.spellcheck = false;
    input.autocomplete = 'off';
    input.value = current[i];
    input.title = ARG_HINTS[arg.type](arg);
    input.setAttribute('aria-label', `${arg.name} for ${p.label}`);
    const commit = () => {
      if (input.value.trim() === current[i]) return;
      current[i] = input.value.trim();
      const problem = onChange([...current]);
      error.textContent = problem ?? '';
      input.toggleAttribute('aria-invalid', Boolean(problem));
    };
    input.addEventListener('change', commit);
    input.addEventListener('keydown', (e) => {
      if (e.key === 'Enter') {
        e.preventDefault();
        commit();
      } else if (arg.type === 'whole' && (e.key === 'ArrowUp' || e.key === 'ArrowDown')) {
        const next = Number(input.value) + (e.key === 'ArrowUp' ? 1 : -1);
        if (!Number.isInteger(next) || next < arg.min || next > arg.max) return;
        e.preventDefault();
        input.value = String(next);
        commit();
      }
    });
    label.append(`${arg.name} = `, input);
    wrap.appendChild(label);
  });
  wrap.appendChild(error);
  return wrap;
}

/** The arguments in a name such as `num_colorings(line(G),3)`, or the usual ones. */
export function argumentsOf(p) {
  if (p.args.length === 0) return [];
  const inner = p.name.slice(p.name.indexOf('(') + 1, -1).split(',');
  return inner.slice(-p.args.length);
}

/**
 * Fill a value cell. A value that ran out of time gets a button that calls `onRetry`.
 */
export function renderValue(cell, name, value, status, onRetry) {
  if (typeof value === 'boolean') cell.dataset.bool = String(value);
  else delete cell.dataset.bool;
  cell.dataset.weak = String(value === 'too large' || status === 'failed');
  cell.title = '';
  if (status === 'failed') cell.title = 'Needs more memory than the browser allows. The command line may still compute it.';
  else if (value === 'too large') cell.title = 'Needs more memory than there is for a graph of this size.';
  else if (value === null) cell.title = 'Undefined for this graph.';
  if (status !== 'slow') {
    cell.textContent = valueText(value, status, 4);
    return;
  }
  if (cell.querySelector('button')) return;
  const btn = document.createElement('button');
  btn.type = 'button';
  btn.className = 'prop-retry-btn';
  btn.textContent = 'slow ↻';
  btn.title = 'Stopped after 3 seconds. Click to compute it without a time limit.';
  btn.setAttribute('aria-label', `Compute ${name} without a time limit`);
  btn.addEventListener('click', onRetry);
  cell.replaceChildren(btn);
}

/**
 * Show properties under their group headings. `opts` has `kind`, `isOpen(group, index)`,
 * `fill(cell, p)`, which writes the value, `onRename(p)`, called after the arguments changed, and
 * `onUse(p)` for the button that makes a requirement of the value, described by `useLabel(p)`.
 * Returns the value cells by property.
 */
export function renderPropertyList(container, properties, opts) {
  const cells = new Map();
  const groups = new Map();
  for (const p of properties) {
    if (!groups.has(p.group)) groups.set(p.group, []);
    groups.get(p.group).push(p);
  }
  const sections = [...groups].map(([group, items], index) => {
    const details = document.createElement('details');
    details.className = 'prop-group';
    details.dataset.group = group;
    details.open = opts.isOpen(group, index);
    const summary = document.createElement('summary');
    summary.className = 'prop-group-summary';
    const title = document.createElement('span');
    title.textContent = group;
    const count = document.createElement('span');
    count.className = 'prop-group-count';
    count.textContent = String(items.length);
    summary.append(title, count);
    const rows = document.createElement('div');
    rows.className = 'prop-rows';
    rows.append(...items.map((p) => propertyRow(p, cells, opts)));
    details.append(summary, rows);
    return details;
  });
  container.replaceChildren(...sections);
  return cells;
}

function propertyRow(p, cells, opts) {
  const row = document.createElement('div');
  row.className = 'prop-row';
  const label = document.createElement('span');
  label.className = 'prop-row-label';
  label.textContent = p.label;
  const cell = document.createElement('span');
  cell.className = 'prop-row-val';
  cells.set(p, cell);
  const use = document.createElement('button');
  use.type = 'button';
  use.className = 'prop-constrain-btn';
  use.textContent = '+';
  use.addEventListener('click', () => opts.onUse(p));
  const refresh = () => {
    label.title = `${p.name} — ${p.desc}`;
    use.title = opts.useLabel(p);
    use.setAttribute('aria-label', opts.useLabel(p));
    opts.fill(cell, p);
  };
  row.append(label, cell, use);
  if (p.args.length > 0) {
    row.appendChild(
      argumentFields(p, argumentsOf(p), (values) => {
        const res = applyProperty(opts.kind, p, values);
        if (!res.ok) return res.error;
        p.name = res.name;
        opts.onRename(p);
        refresh();
        return null;
      }),
    );
  }
  refresh();
  return row;
}
