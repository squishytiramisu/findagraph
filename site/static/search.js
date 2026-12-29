// The search field of the results page. The search itself is Rust: site/search, compiled to
// search.wasm. This file passes the query on and shows the lines of the index that it returns.

const $ = (id) => document.getElementById(id);
const field = $('query');
const buttons = [...document.querySelectorAll('#filters button')];
const base = new URL('../', location.href);
const encoder = new TextEncoder();
const PAGE = 100;

let wasm;
let lines;

function pass(text) {
  const bytes = encoder.encode(text);
  const at = wasm.allocate(bytes.length);
  new Uint8Array(wasm.memory.buffer, at, bytes.length).set(bytes);
  return [at, bytes.length];
}

function search(query) {
  const count = wasm.search(...pass(query));
  return new Uint32Array(wasm.memory.buffer, wasm.found(), count).slice();
}

function element(tag, text, className) {
  const node = document.createElement(tag);
  if (text) node.textContent = text;
  if (className) node.className = className;
  return node;
}

/** A paragraph in which `γ_t` has a subscript, by the same rule as in site/src/markdown.rs. */
function paragraph(text) {
  const node = element('p');
  text.split(/(?<![\p{L}_])(?=\p{L}_[\p{L}\p{N}](?![\p{L}\p{N}_]))/u).forEach((part, i) => {
    const symbol = i > 0 || /^\p{L}_[\p{L}\p{N}](?![\p{L}\p{N}_])/u.test(part);
    if (symbol) node.append(part[0], element('sub', part[2]), part.slice(3));
    else node.append(part);
  });
  return node;
}

function item(line) {
  const [, label, address, title, summary, badge, tags] = line.split('\t');
  const node = element('li');
  const link = element('a');
  link.href = new URL(address, base);
  link.append(element('span', label, 'id'), ` ${title}`);
  node.append(link, paragraph(summary));
  if (badge) {
    const status = element('p');
    status.append(element('span', badge, `badge ${tags.split(' ')[0]}`));
    if (tags.split(' ').includes('new')) status.append(' ', element('span', 'No earlier statement found', 'badge new'));
    node.append(status);
  }
  return node;
}

function show() {
  const tags = buttons.filter((b) => b.getAttribute('aria-pressed') === 'true').map((b) => `is:${b.dataset.tag}`);
  const query = [...tags, field.value.trim()].filter(Boolean).join(' ');
  const url = new URL(location.href);
  if (query) url.searchParams.set('q', query);
  else url.searchParams.delete('q');
  history.replaceState(null, '', url);

  const list = $('found');
  $('all').hidden = Boolean(query);
  list.hidden = !query;
  if (!query) {
    list.replaceChildren();
    $('count').textContent = '';
    return;
  }
  const found = search(query);
  $('count').textContent = found.length === 0 ? 'Nothing found.' : found.length === 1 ? '1 match' : `${found.length} matches`;
  const add = (from) => {
    list.append(...[...found.slice(from, from + PAGE)].map((i) => item(lines[i])));
    if (from + PAGE >= found.length) return;
    const node = element('li');
    const more = element('button', 'Show more');
    more.type = 'button';
    more.addEventListener('click', () => {
      node.remove();
      add(from + PAGE);
      list.children[from + PAGE].querySelector('a').focus();
    });
    node.append(more);
    list.append(node);
  };
  list.replaceChildren();
  add(0);
}

/** Puts the query of the address into the field and the buttons. */
function readAddress() {
  const words = (new URL(location.href).searchParams.get('q') ?? '').split(/\s+/).filter(Boolean);
  const known = new Set(buttons.map((b) => `is:${b.dataset.tag}`));
  for (const b of buttons) b.setAttribute('aria-pressed', String(words.includes(`is:${b.dataset.tag}`)));
  field.value = words.filter((w) => !known.has(w)).join(' ');
}

try {
  const [module, index] = await Promise.all([
    WebAssembly.instantiateStreaming(fetch('search.wasm')),
    fetch('index.tsv').then((r) => (r.ok ? r.text() : Promise.reject(new Error(r.statusText)))),
  ]);
  wasm = module.instance.exports;
  lines = index.split('\n');
  wasm.load(...pass(index));
  // Without the search, the page still lists every result.
  $('search').hidden = false;
  readAddress();
  show();
  field.addEventListener('input', show);
  $('search').addEventListener('submit', (e) => e.preventDefault());
  for (const b of buttons) {
    b.addEventListener('click', () => {
      b.setAttribute('aria-pressed', String(b.getAttribute('aria-pressed') !== 'true'));
      show();
    });
  }
} catch (error) {
  console.error('The search did not load.', error);
}
