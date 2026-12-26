/**
 * Publication-grade inline SVG renderers for graph eigenvalue spectra
 * and degree distributions. Pure ES module, zero dependencies.
 */

const SVG_NS = 'http://www.w3.org/2000/svg';

const PALETTE = {
  ink: '#171715',
  muted: '#5e5c55',
  rule: '#e4e1d9',
  ruleStrong: '#c9c4b8',
  accent: '#1d4ed8',
  accentSoft: 'rgba(29, 78, 216, 0.14)',
  surface: '#ffffff',
};

const MONO = 'ui-monospace, SFMono-Regular, Menlo, Consolas, monospace';

function svgEl(tag, attrs = {}, parent = null) {
  const el = document.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs)) {
    if (v !== undefined && v !== null) {
      el.setAttribute(k, String(v));
    }
  }
  if (parent) parent.appendChild(el);
  return el;
}

function niceStep(range, targetTicks = 4) {
  if (!Number.isFinite(range) || range <= 0) return 1;
  const rough = range / targetTicks;
  const pow = Math.pow(10, Math.floor(Math.log10(rough)));
  const frac = rough / pow;
  if (frac <= 1) return 1 * pow;
  if (frac <= 2) return 2 * pow;
  if (frac <= 2.5) return 2.5 * pow;
  if (frac <= 5) return 5 * pow;
  return 10 * pow;
}

function formatTick(value) {
  if (Math.abs(value) < 1e-9) return '0';
  const abs = Math.abs(value);
  if (abs >= 100 || Number.isInteger(Math.round(value * 1e6) / 1e6)) {
    return String(Math.round(value * 1e6) / 1e6);
  }
  if (abs >= 1) return value.toFixed(1).replace(/\.0$/, '');
  return value.toFixed(2).replace(/0+$/, '').replace(/\.$/, '');
}

function formatExact(value) {
  if (!Number.isFinite(value)) return String(value);
  const rounded = Math.abs(value) < 1e-10 ? 0 : value;
  const fixed = rounded.toFixed(6);
  return fixed.replace(/(\.\d{2,}?)0+$/, '$1');
}

function ensureTooltip(container) {
  const pos = getComputedStyle(container).position;
  if (pos === 'static') {
    container.style.position = 'relative';
  }
  let tip = container.querySelector('.chart-tooltip');
  if (!tip) {
    tip = document.createElement('div');
    tip.className = 'chart-tooltip';
    tip.hidden = true;
    Object.assign(tip.style, {
      position: 'absolute',
      pointerEvents: 'none',
      zIndex: '20',
      padding: '3px 6px',
      border: `1px solid ${PALETTE.ruleStrong}`,
      borderRadius: '2px',
      background: PALETTE.surface,
      color: PALETTE.ink,
      fontFamily: MONO,
      fontSize: '11px',
      fontVariantNumeric: 'tabular-nums',
      lineHeight: '1.35',
      whiteSpace: 'nowrap',
      transform: 'translate(-50%, calc(-100% - 8px))',
    });
    container.appendChild(tip);
  }
  return tip;
}

function positionTooltip(tip, container, clientX, clientY, htmlText) {
  const rect = container.getBoundingClientRect();
  const rawX = clientX - rect.left;
  const rawY = clientY - rect.top;
  tip.textContent = htmlText;
  tip.hidden = false;
  const halfW = tip.offsetWidth / 2;
  const minX = halfW + 4;
  const maxX = Math.max(minX, rect.width - halfW - 4);
  const clampedX = Math.min(maxX, Math.max(minX, rawX));
  const clampedY = Math.max(tip.offsetHeight + 10, rawY);
  tip.style.left = `${clampedX}px`;
  tip.style.top = `${clampedY}px`;
}

function renderEmpty(container, message, height = 148) {
  container.replaceChildren();
  const svg = svgEl('svg', {
    viewBox: `0 0 280 ${height}`,
    width: '100%',
    height: String(height),
    role: 'img',
    'aria-label': message,
    class: 'chart-svg chart-svg--empty',
  });
  svgEl('rect', {
    x: 0.5,
    y: 0.5,
    width: 279,
    height: height - 1,
    fill: PALETTE.surface,
    stroke: PALETTE.rule,
    'stroke-width': 1,
  }, svg);
  const text = svgEl('text', {
    x: 140,
    y: height / 2 + 4,
    'text-anchor': 'middle',
    fill: PALETTE.muted,
    'font-family': MONO,
    'font-size': 11,
  }, svg);
  text.textContent = message;
  container.appendChild(svg);
}

function computeMultiplicity(values, index, eps = 1e-4) {
  const target = values[index];
  let count = 0;
  for (let i = 0; i < values.length; i++) {
    if (Math.abs(values[i] - target) <= eps) count++;
  }
  return count;
}

const MAX_STEMS = 200;

/**
 * Render a sorted eigenvalue stem plot into `container`.
 * @param {HTMLElement} container
 * @param {number[]} eigenvalues
 * @param {{ mode?: 'adjacency'|'laplacian', height?: number, width?: number }} [options]
 */
export function renderSpectrum(container, eigenvalues, options = {}) {
  if (!container) return;
  const mode = options.mode === 'laplacian' ? 'laplacian' : 'adjacency';
  const height = Number.isFinite(options.height) ? options.height : 152;
  const width = Number.isFinite(options.width)
    ? options.width
    : Math.max(240, Math.round(container.clientWidth || 268));

  const vals = Array.isArray(eigenvalues)
    ? eigenvalues.filter((v) => Number.isFinite(v)).slice().sort((a, b) => a - b)
    : [];

  if (vals.length === 0) {
    renderEmpty(container, 'No eigenvalues', height);
    return;
  }

  const pad = { top: 14, right: 12, bottom: 24, left: 36 };
  const plotW = Math.max(40, width - pad.left - pad.right);
  const plotH = Math.max(40, height - pad.top - pad.bottom);

  let yMin = Math.min(0, vals[0]);
  let yMax = Math.max(0, vals[vals.length - 1]);
  if (mode === 'laplacian') {
    yMin = Math.min(0, vals[0]);
  }
  if (Math.abs(yMax - yMin) < 1e-6) {
    yMin -= 1;
    yMax += 1;
  }
  const span = yMax - yMin;
  const step = niceStep(span, 4);
  const tickMin = Math.floor((yMin - span * 0.05) / step) * step;
  const tickMax = Math.ceil((yMax + span * 0.05) / step) * step;
  const domainSpan = Math.max(1e-9, tickMax - tickMin);

  const yOf = (v) => pad.top + ((tickMax - v) / domainSpan) * plotH;
  const n = vals.length;
  // Beyond this many the stems merge, so show an evenly spaced selection.
  const shown = Math.min(n, MAX_STEMS);
  const indexOf = (k) => (shown === n ? k : Math.round((k * (n - 1)) / (shown - 1)));
  const xOf = (i) => {
    if (n === 1) return pad.left + plotW / 2;
    const inset = Math.min(10, plotW / (shown * 2));
    return pad.left + inset + (i / (n - 1)) * (plotW - inset * 2);
  };

  container.replaceChildren();
  const svg = svgEl('svg', {
    viewBox: `0 0 ${width} ${height}`,
    width: '100%',
    height: String(height),
    role: 'img',
    'aria-label': `${mode === 'laplacian' ? 'Laplacian' : 'Adjacency'} eigenvalue spectrum with ${n} eigenvalues from ${formatExact(vals[0])} to ${formatExact(vals[n - 1])}`,
    class: 'chart-svg chart-svg--spectrum',
    style: 'display:block;overflow:visible;',
  });

  // Subtle horizontal grid + Y ticks
  const yTicks = [];
  for (let t = tickMin; t <= tickMax + step * 0.001; t += step) {
    const clean = Math.abs(t) < step * 1e-6 ? 0 : t;
    yTicks.push(clean);
  }
  for (const t of yTicks) {
    const y = Math.round(yOf(t)) + 0.5;
    svgEl('line', {
      x1: pad.left,
      y1: y,
      x2: width - pad.right,
      y2: y,
      stroke: t === 0 ? PALETTE.ruleStrong : PALETTE.rule,
      'stroke-width': 1,
      'shape-rendering': 'crispEdges',
    }, svg);
    const label = svgEl('text', {
      x: pad.left - 6,
      y: y + 3,
      'text-anchor': 'end',
      fill: PALETTE.muted,
      'font-family': MONO,
      'font-size': 10,
      style: 'font-variant-numeric: tabular-nums;',
    }, svg);
    label.textContent = formatTick(t);
  }

  // Left axis hairline
  svgEl('line', {
    x1: pad.left + 0.5,
    y1: pad.top,
    x2: pad.left + 0.5,
    y2: pad.top + plotH,
    stroke: PALETTE.ruleStrong,
    'stroke-width': 1,
    'shape-rendering': 'crispEdges',
  }, svg);

  // Zero baseline for stems
  const yZero = yOf(Math.min(tickMax, Math.max(tickMin, 0)));

  // X ticks (first, middle if n >= 5, last)
  const xTickIndices = n === 1
    ? [0]
    : n <= 4
      ? Array.from({ length: n }, (_, i) => i)
      : [0, Math.floor((n - 1) / 2), n - 1];

  for (const i of xTickIndices) {
    const x = Math.round(xOf(i)) + 0.5;
    svgEl('line', {
      x1: x,
      y1: pad.top + plotH,
      x2: x,
      y2: pad.top + plotH + 4,
      stroke: PALETTE.ruleStrong,
      'stroke-width': 1,
      'shape-rendering': 'crispEdges',
    }, svg);
    const txt = svgEl('text', {
      x,
      y: height - 6,
      'text-anchor': i === 0 && n > 1 ? 'start' : i === n - 1 && n > 1 ? 'end' : 'middle',
      fill: PALETTE.muted,
      'font-family': MONO,
      'font-size': 10,
      style: 'font-variant-numeric: tabular-nums;',
    }, svg);
    txt.textContent = String(i + 1);
  }

  // Axis symbol
  const sym = svgEl('text', {
    x: width - pad.right,
    y: height - 6,
    'text-anchor': 'end',
    fill: PALETTE.muted,
    'font-family': MONO,
    'font-size': 9.5,
    opacity: n > 4 ? '0' : '1',
  }, svg);
  sym.textContent = mode === 'laplacian' ? 'μ' : 'λ';

  const stemsGroup = svgEl('g', { class: 'spectrum-stems' }, svg);
  const hitsGroup = svgEl('g', { class: 'spectrum-hits' }, svg);
  const radius = n <= 16 ? 3 : n <= 32 ? 2.2 : 1.7;
  const symbol = mode === 'laplacian' ? 'μ' : 'λ';

  container.appendChild(svg);
  const tip = ensureTooltip(container);

  const hitHalf = Math.max(4, Math.min(12, plotW / (shown * 2)));
  const stemRefs = [];

  for (let k = 0; k < shown; k++) {
    const i = indexOf(k);
    const val = vals[i];
    const x = xOf(i);
    const y = yOf(val);
    const stem = svgEl('line', {
      x1: x,
      y1: yZero,
      x2: x,
      y2: y,
      stroke: PALETTE.accent,
      'stroke-width': n <= 24 ? 1.5 : 1.1,
      opacity: '0.82',
    }, stemsGroup);
    const dot = svgEl('circle', {
      cx: x,
      cy: y,
      r: radius,
      fill: PALETTE.accent,
      stroke: PALETTE.surface,
      'stroke-width': 1,
    }, stemsGroup);
    stemRefs.push({ stem, dot });

    const mult = computeMultiplicity(vals, i);
    const multText = mult > 1 ? ` (mult ${mult})` : '';
    const label = `${symbol}${i + 1} = ${formatExact(val)}${multText}`;

    const hit = svgEl('rect', {
      x: Math.max(pad.left, x - hitHalf),
      y: pad.top,
      width: hitHalf * 2,
      height: plotH,
      fill: 'transparent',
      tabindex: '0',
      'aria-label': label,
      style: 'cursor:crosshair;outline:none;',
    }, hitsGroup);

    const activate = (clientX, clientY) => {
      stem.setAttribute('stroke-width', '2.2');
      stem.setAttribute('opacity', '1');
      dot.setAttribute('r', String(radius + 1.5));
      positionTooltip(tip, container, clientX, clientY, label);
    };
    const deactivate = () => {
      stem.setAttribute('stroke-width', n <= 24 ? '1.5' : '1.1');
      stem.setAttribute('opacity', '0.82');
      dot.setAttribute('r', String(radius));
      tip.hidden = true;
    };

    hit.addEventListener('pointerenter', (e) => activate(e.clientX, e.clientY));
    hit.addEventListener('pointermove', (e) => positionTooltip(tip, container, e.clientX, e.clientY, label));
    hit.addEventListener('pointerleave', deactivate);
    hit.addEventListener('focus', () => {
      const r = dot.getBoundingClientRect();
      activate(r.left + r.width / 2, r.top);
    });
    hit.addEventListener('blur', deactivate);
  }
}

function normalizeDegreeData(input) {
  if (!input) return [];
  const counts = new Map();

  if (input instanceof Map) {
    for (const [d, c] of input.entries()) {
      const deg = Number(d);
      const cnt = Number(c);
      if (Number.isFinite(deg) && Number.isFinite(cnt) && cnt > 0) {
        counts.set(deg, (counts.get(deg) || 0) + cnt);
      }
    }
  } else if (Array.isArray(input)) {
    if (input.length === 0) return [];
    if (typeof input[0] === 'object' && input[0] !== null && 'degree' in input[0]) {
      for (const item of input) {
        const deg = Number(item.degree);
        const cnt = Number(item.count);
        if (Number.isFinite(deg) && Number.isFinite(cnt) && cnt > 0) {
          counts.set(deg, (counts.get(deg) || 0) + cnt);
        }
      }
    } else {
      // Raw degree sequence: number[]
      for (const d of input) {
        const deg = Number(d);
        if (Number.isFinite(deg)) {
          counts.set(deg, (counts.get(deg) || 0) + 1);
        }
      }
    }
  } else if (typeof input === 'object') {
    for (const [k, v] of Object.entries(input)) {
      const deg = Number(k);
      const cnt = Number(v);
      if (Number.isFinite(deg) && Number.isFinite(cnt) && cnt > 0) {
        counts.set(deg, (counts.get(deg) || 0) + cnt);
      }
    }
  }

  return Array.from(counts.entries())
    .sort((a, b) => a[0] - b[0])
    .map(([degree, count]) => ({ degree, count }));
}

/**
 * Render an exact-integer degree distribution bar chart into `container`.
 * @param {HTMLElement} container
 * @param {number[]|Map<number,number>|Record<string,number>|Array<{degree:number,count:number}>} degreeData
 * @param {{ height?: number, width?: number }} [options]
 */
export function renderDegreeChart(container, degreeData, options = {}) {
  if (!container) return;
  const height = Number.isFinite(options.height) ? options.height : 132;
  const width = Number.isFinite(options.width)
    ? options.width
    : Math.max(240, Math.round(container.clientWidth || 268));

  const bins = normalizeDegreeData(degreeData);
  if (bins.length === 0) {
    renderEmpty(container, 'No vertices', height);
    return;
  }

  const totalVertices = bins.reduce((sum, b) => sum + b.count, 0);
  const maxCount = bins.reduce((m, b) => Math.max(m, b.count), 1);

  const minDeg = bins[0].degree;
  const maxDeg = bins[bins.length - 1].degree;
  const spanDeg = maxDeg - minDeg + 1;

  // Fill intermediate zero-count degrees if range is compact
  const displayBins = spanDeg <= 16
    ? Array.from({ length: spanDeg }, (_, idx) => {
        const d = minDeg + idx;
        const found = bins.find((b) => b.degree === d);
        return { degree: d, count: found ? found.count : 0 };
      })
    : bins;

  const pad = { top: 18, right: 12, bottom: 24, left: 32 };
  const plotW = Math.max(40, width - pad.left - pad.right);
  const plotH = Math.max(36, height - pad.top - pad.bottom);

  const yStep = Math.max(1, Math.ceil(niceStep(maxCount, 3)));
  const yMax = Math.max(yStep, Math.ceil(maxCount / yStep) * yStep);
  const yOf = (c) => pad.top + ((yMax - c) / yMax) * plotH;

  container.replaceChildren();
  const svg = svgEl('svg', {
    viewBox: `0 0 ${width} ${height}`,
    width: '100%',
    height: String(height),
    role: 'img',
    'aria-label': `Degree distribution across ${totalVertices} vertices, degrees ${minDeg} to ${maxDeg}`,
    class: 'chart-svg chart-svg--degrees',
    style: 'display:block;overflow:visible;',
  });

  // Integer Y ticks & hairline grid
  for (let t = 0; t <= yMax; t += yStep) {
    const y = Math.round(yOf(t)) + 0.5;
    svgEl('line', {
      x1: pad.left,
      y1: y,
      x2: width - pad.right,
      y2: y,
      stroke: t === 0 ? PALETTE.ruleStrong : PALETTE.rule,
      'stroke-width': 1,
      'shape-rendering': 'crispEdges',
    }, svg);
    const label = svgEl('text', {
      x: pad.left - 6,
      y: y + 3,
      'text-anchor': 'end',
      fill: PALETTE.muted,
      'font-family': MONO,
      'font-size': 10,
      style: 'font-variant-numeric: tabular-nums;',
    }, svg);
    label.textContent = String(t);
  }

  // Left axis hairline
  svgEl('line', {
    x1: pad.left + 0.5,
    y1: pad.top,
    x2: pad.left + 0.5,
    y2: pad.top + plotH,
    stroke: PALETTE.ruleStrong,
    'stroke-width': 1,
    'shape-rendering': 'crispEdges',
  }, svg);

  const count = displayBins.length;
  const slotW = plotW / count;
  const barW = Math.max(4, Math.min(34, slotW * 0.62));

  container.appendChild(svg);
  const tip = ensureTooltip(container);

  displayBins.forEach((bin, i) => {
    const cx = pad.left + slotW * (i + 0.5);
    const x = cx - barW / 2;
    const y = yOf(bin.count);
    const h = Math.max(0, pad.top + plotH - y);

    const bar = svgEl('rect', {
      x,
      y: bin.count > 0 ? y : pad.top + plotH,
      width: barW,
      height: h,
      fill: bin.count > 0 ? PALETTE.accent : 'transparent',
      opacity: '0.88',
      rx: 1,
    }, svg);

    // Tabular count above nonzero bar when room allows
    if (bin.count > 0 && count <= 12) {
      const cntTxt = svgEl('text', {
        x: cx,
        y: Math.max(11, y - 4),
        'text-anchor': 'middle',
        fill: PALETTE.ink,
        'font-family': MONO,
        'font-size': 10,
        style: 'font-variant-numeric: tabular-nums;',
      }, svg);
      cntTxt.textContent = String(bin.count);
    }

    // X integer degree label
    const showX = count <= 12 || i === 0 || i === count - 1 || i % Math.ceil(count / 8) === 0;
    if (showX) {
      const degTxt = svgEl('text', {
        x: cx,
        y: height - 6,
        'text-anchor': 'middle',
        fill: PALETTE.muted,
        'font-family': MONO,
        'font-size': 10,
        style: 'font-variant-numeric: tabular-nums;',
      }, svg);
      degTxt.textContent = String(bin.degree);
    }

    if (bin.count > 0) {
      const pct = totalVertices > 0 ? ((bin.count / totalVertices) * 100).toFixed(1) : '0.0';
      const label = `deg ${bin.degree}: ${bin.count} (${pct}%)`;
      const hit = svgEl('rect', {
        x: pad.left + slotW * i,
        y: pad.top,
        width: slotW,
        height: plotH,
        fill: 'transparent',
        tabindex: '0',
        'aria-label': label,
        style: 'cursor:crosshair;outline:none;',
      }, svg);

      const activate = (clientX, clientY) => {
        bar.setAttribute('opacity', '1');
        positionTooltip(tip, container, clientX, clientY, label);
      };
      const deactivate = () => {
        bar.setAttribute('opacity', '0.88');
        tip.hidden = true;
      };

      hit.addEventListener('pointerenter', (e) => activate(e.clientX, e.clientY));
      hit.addEventListener('pointermove', (e) => positionTooltip(tip, container, e.clientX, e.clientY, label));
      hit.addEventListener('pointerleave', deactivate);
      hit.addEventListener('focus', () => {
        const r = bar.getBoundingClientRect();
        activate(r.left + r.width / 2, r.top);
      });
      hit.addEventListener('blur', deactivate);
    }
  });
}
