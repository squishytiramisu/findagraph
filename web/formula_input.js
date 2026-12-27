/**
 * Suggestions while a formula is typed. The engine supplies all names; this only finds those that
 * match the word at the caret and inserts the chosen one.
 */

const MAX_SHOWN = 9;

/** Everything a formula about `properties` can contain, given the engine's vocabulary. */
export function formulaWords(properties, vocabulary) {
  return {
    names: [
      ...properties.map((p) => ({ text: p.id, label: p.label, desc: p.desc })),
      ...vocabulary.aliases
        .filter((a) => a.name !== a.means)
        .map((a) => ({ text: a.name, label: '', desc: `Short for ${a.means}` })),
      ...vocabulary.functions.map((f) => ({ text: `${f}()`, label: '', desc: 'Function' })),
    ],
    bases: new Set([...properties.map((p) => p.base), ...vocabulary.aliases.map((a) => a.name)]),
    constructions: vocabulary.constructions.map((c) => ({ text: `${c.name}(G)`, label: '', desc: c.desc })),
  };
}

/** What fits at the end of `before`: `{ word, items }`. */
function matches(before, words, simple) {
  const word = /[A-Za-z_]\w*$/.exec(before)?.[0] ?? '';
  const query = word.toLowerCase();
  const opener = /([A-Za-z_]\w*)\s*\(\s*$/.exec(before.slice(0, before.length - word.length))?.[1];
  const insideConstruction = words.constructions.some((c) => c.text === `${opener}(G)`);
  if (simple && opener && (words.bases.has(opener) || insideConstruction)) {
    return { word, items: words.constructions.filter((c) => c.text.startsWith(query)) };
  }
  if (query.length < 2) return { word, items: [] };
  const rank = (w) => {
    const text = w.text.toLowerCase();
    if (text === query) return 0;
    if (text.startsWith(query)) return 1;
    if (text.includes(query)) return 2;
    return w.label.toLowerCase().includes(query) ? 3 : 4;
  };
  const items = words.names
    .map((w) => ({ w, r: rank(w) }))
    .filter(({ r }) => r < 4)
    .sort((a, b) => a.r - b.r)
    .map(({ w }) => w);
  return { word, items: items.length === 1 && items[0].text === word ? [] : items };
}

/**
 * Show suggestions below a text field. `getWords()` returns `formulaWords(...)`, or null while the
 * engine loads, and `takesConstructions()` whether properties can be applied to `line(G)` and such.
 */
export function attachSuggestions(field, getWords, takesConstructions) {
  const list = document.createElement('ul');
  list.className = 'suggestions';
  list.id = `${field.id}-suggestions`;
  list.setAttribute('role', 'listbox');
  list.setAttribute('aria-label', 'Suggestions');
  list.hidden = true;
  field.after(list);
  field.setAttribute('aria-autocomplete', 'list');
  field.setAttribute('aria-controls', list.id);

  let shown = [];
  let active = -1;
  let word = '';
  let caret = 0;

  const close = () => {
    list.hidden = true;
    shown = [];
    active = -1;
    field.removeAttribute('aria-activedescendant');
  };

  const setActive = (i) => {
    active = i;
    [...list.children].forEach((li, k) => li.setAttribute('aria-selected', String(k === i)));
    if (i < 0) field.removeAttribute('aria-activedescendant');
    else field.setAttribute('aria-activedescendant', list.children[i].id);
  };

  const accept = (item) => {
    const end = field.selectionStart;
    const start = end - word.length;
    field.setRangeText(item.text, start, end, 'end');
    // The part in parentheses is an example to change.
    const open = item.text.indexOf('(');
    if (open >= 0) field.setSelectionRange(start + open + 1, start + item.text.length - 1);
    close();
    field.focus();
    field.dispatchEvent(new Event('input', { bubbles: true }));
    close();
  };

  const update = () => {
    const words = getWords();
    if (!words || field.selectionStart !== field.selectionEnd) {
      close();
      return;
    }
    const found = matches(field.value.slice(0, field.selectionStart), words, takesConstructions());
    word = found.word;
    caret = field.selectionStart;
    shown = found.items.slice(0, MAX_SHOWN);
    list.replaceChildren(
      ...shown.map((item, i) => {
        const li = document.createElement('li');
        li.id = `${list.id}-${i}`;
        li.setAttribute('role', 'option');
        const name = document.createElement('span');
        name.className = 'mono';
        name.textContent = item.text;
        const desc = document.createElement('span');
        desc.className = 'suggestion-desc';
        desc.textContent = item.desc;
        li.append(name, desc);
        // Pressing must not take the focus from the field, which would close the list.
        li.addEventListener('pointerdown', (e) => e.preventDefault());
        li.addEventListener('mousedown', (e) => e.preventDefault());
        li.addEventListener('click', () => accept(item));
        return li;
      }),
    );
    list.hidden = shown.length === 0;
    setActive(-1);
  };

  field.addEventListener('input', update);
  field.addEventListener('blur', close);
  // The suggestions belong to the word before the caret.
  for (const type of ['keyup', 'pointerup']) {
    field.addEventListener(type, () => {
      if (!list.hidden && field.selectionStart !== caret) close();
    });
  }
  field.addEventListener('keydown', (e) => {
    if (list.hidden) return;
    if (e.key === 'ArrowDown') setActive((active + 1) % shown.length);
    else if (e.key === 'ArrowUp') setActive((active <= 0 ? shown.length : active) - 1);
    else if ((e.key === 'Enter' || e.key === 'Tab') && active >= 0 && !e.ctrlKey && !e.metaKey) accept(shown[active]);
    else if (e.key === 'Escape') close();
    else return;
    e.preventDefault();
    e.stopPropagation();
  });
}
