/** Text for property values, shared by the views. */

/** What the engine sends for a count past the range of numbers. */
const OUT_OF_RANGE = { overflow: '> 1.79e308', '-overflow': '< -1.79e308' };

export function fmtNum(val, digits = 3) {
  if (val === Infinity) return '∞';
  if (val === -Infinity) return '-∞';
  if (val === null || val === undefined || Number.isNaN(val)) return '—';
  if (typeof val === 'boolean') return val ? 'true' : 'false';
  if (typeof val === 'number') {
    // Counts past 2^53 are rounded to the nearest number that JavaScript can hold.
    if (Math.abs(val) > Number.MAX_SAFE_INTEGER) return `≈ ${val.toExponential(digits)}`;
    if (Number.isInteger(val)) return String(val);
    const cleaned = Math.abs(val) < 1e-10 ? 0 : val;
    return cleaned.toFixed(digits).replace(/(\.\d+?)0+$/, '$1').replace(/\.0$/, '');
  }
  return OUT_OF_RANGE[val] ?? String(val);
}

const STATUS_TEXT = { pending: '…', slow: 'slow', failed: 'n/a' };

/** Text for a value, or a placeholder for its status while there is none. */
export function valueText(value, status, digits) {
  return STATUS_TEXT[status] ?? fmtNum(value, digits);
}

/** A duration such as `0.42 ms`, `12.3 ms` or `1250 ms`. */
export function fmtMs(ms) {
  return ms < 1 ? `${ms.toFixed(2)} ms` : ms < 10 ? `${ms.toFixed(1)} ms` : `${Math.round(ms)} ms`;
}
