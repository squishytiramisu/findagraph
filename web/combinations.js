/**
 * The Combinations view: a table of which values two parameters can have, while the others are
 * fixed or free. The engine decides every cell; this file draws the table.
 */

import { isWasmReady, wasmCombinationTable, wasmExplainCombination, wasmListParameters } from './wasm_bridge.js';

const $ = (id) => document.getElementById(id);

const LARGEST = 16;
const MEANING = { x: 'impossible', o: 'possible', '?': 'not decided' };
const MARK = { x: '×', o: '', '?': '?' };

function element(tag, attributes = {}, ...children) {
  const el = document.createElement(tag);
  for (const [key, value] of Object.entries(attributes)) el.setAttribute(key, value);
  el.append(...children);
  return el;
}

export function createCombinationsView({ openGraph6, openQuery }) {
  let parameters = [];
  let selected = null;

  const row = () => $('comb-row').value;
  const column = () => $('comb-column').value;
  const input = (symbol) => $(`comb-value-${parameters.findIndex((p) => p.symbol === symbol)}`);

  /** The parameters with a fixed value, as in `n=9, ω=3`. */
  function fixedValues() {
    return parameters
      .filter((p) => p.symbol !== row() && p.symbol !== column() && input(p.symbol).value !== '')
      .map((p) => `${p.symbol}=${input(p.symbol).value}`)
      .join(', ');
  }

  function build() {
    parameters.forEach((p, i) => {
      const id = `comb-value-${i}`;
      const field = element('input', { id, type: 'number', min: '0', step: '1', placeholder: 'any', class: 'input-num' });
      field.addEventListener('input', update);
      const label = element('label', { for: id, class: 'field-label' }, element('b', {}, p.symbol), ` ${p.label}`);
      $('comb-values').append(element('div', {}, label, field));
      for (const list of ['comb-row', 'comb-column']) {
        $(list).append(element('option', { value: p.symbol }, `${p.symbol} ${p.label}`));
      }
    });
    $('comb-row').value = 'ω';
    $('comb-column').value = 'α';
    input('n').value = '8';
    for (const [list, other] of [['comb-row', 'comb-column'], ['comb-column', 'comb-row']]) {
      let previous = $(list).value;
      $(list).addEventListener('change', () => {
        // The same parameter on both sides means that the two change places.
        if ($(list).value === $(other).value) {
          $(other).value = previous;
          $(other).dispatchEvent(new Event('swap'));
        }
        previous = $(list).value;
        update();
      });
      $(list).addEventListener('swap', () => {
        previous = $(list).value;
      });
    }
    $('comb-table').addEventListener('click', (event) => {
      const button = event.target.closest('button');
      if (button) select(button);
    });
    $('comb-table').addEventListener('keydown', moveSelection);
    $('comb-open').addEventListener('click', () => openGraph6($('comb-open').dataset.graph6));
    $('comb-search').addEventListener('click', () => openQuery($('comb-search').dataset.query));
  }

  function update() {
    for (const p of parameters) {
      const onSide = p.symbol === row() || p.symbol === column();
      input(p.symbol).disabled = onSide;
      input(p.symbol).placeholder = onSide ? 'on a side' : 'any';
    }
    const answer = wasmCombinationTable({ row: row(), column: column(), largest: LARGEST, fixed: fixedValues() });
    $('comb-about').textContent = answer.ok ? answer.about : answer.error;
    $('comb-table').replaceChildren(...(answer.ok ? drawTable(answer.rows) : []));
    $('comb-detail').hidden = !answer.ok;
    if (answer.ok) select(cell(selected?.i ?? 3, selected?.j ?? 3), false);
  }

  function drawTable(rows) {
    const values = [...rows.keys()];
    const head = element(
      'thead',
      {},
      element(
        'tr',
        {},
        element('th', { scope: 'col', class: 'comb-corner' }, `${row()} \\ ${column()}`),
        ...values.map((j) => element('th', { scope: 'col' }, String(j))),
      ),
    );
    const body = rows.map((cells, i) => {
      const buttons = [...cells].map((c, j) => {
        const name = `${row()} = ${i}, ${column()} = ${j}: ${MEANING[c]}`;
        const attributes = { type: 'button', tabindex: '-1', 'data-cell': c, 'data-i': i, 'data-j': j, 'aria-label': name, title: name };
        return element('td', {}, element('button', attributes, MARK[c]));
      });
      return element('tr', {}, element('th', { scope: 'row' }, String(i)), ...buttons);
    });
    return [head, element('tbody', {}, ...body)];
  }

  const cell = (i, j) => $('comb-table').querySelector(`[data-i="${i}"][data-j="${j}"]`);

  function select(button, focus = true) {
    if (selected) cell(selected.i, selected.j)?.setAttribute('tabindex', '-1');
    $('comb-table').querySelector('[aria-pressed]')?.removeAttribute('aria-pressed');
    selected = { i: Number(button.dataset.i), j: Number(button.dataset.j) };
    button.setAttribute('aria-pressed', 'true');
    button.setAttribute('tabindex', '0');
    if (focus) button.focus();
    const values = [`${row()}=${selected.i}`, `${column()}=${selected.j}`, fixedValues()].filter(Boolean).join(', ');
    const answer = wasmExplainCombination(values);
    $('comb-chosen').textContent = values.replaceAll('=', ' = ');
    $('comb-text').textContent = answer.ok ? answer.text : answer.error;
    $('comb-open').hidden = !answer.graph6;
    $('comb-open').dataset.graph6 = answer.graph6 ?? '';
    $('comb-search').hidden = !answer.query;
    $('comb-search').dataset.query = answer.query ?? '';
  }

  function moveSelection(event) {
    const step = { ArrowUp: [-1, 0], ArrowDown: [1, 0], ArrowLeft: [0, -1], ArrowRight: [0, 1] }[event.key];
    const next = step && selected && cell(selected.i + step[0], selected.j + step[1]);
    if (!next) return;
    event.preventDefault();
    select(next);
  }

  return {
    show() {
      if (!isWasmReady() || parameters.length > 0) return;
      parameters = wasmListParameters();
      build();
      update();
    },
  };
}
