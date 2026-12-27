/**
 * Module worker that runs the Rust WASM solver off the page's main thread.
 * Receives `{ type, req }`, where `type` is one of the `SEARCHES`. Replies with either
 *   { type: 'result', res, elapsedMs }  or  { type: 'unavailable', error }.
 */

import { SEARCHES, getWasmError, initWasm } from './wasm_bridge.js';

const ready = initWasm();

self.onmessage = async (e) => {
  if (!(await ready)) {
    self.postMessage({ type: 'unavailable', error: getWasmError() });
    return;
  }
  self.postMessage({ type: 'started' });
  const t0 = performance.now();
  let res;
  let crashed = false;
  try {
    res = SEARCHES[e.data.type](e.data.req);
  } catch (ex) {
    crashed = true;
    res = { ok: false, error: `WASM solver error: ${ex instanceof Error ? ex.message : String(ex)}` };
  }
  self.postMessage({ type: 'result', res, crashed, elapsedMs: performance.now() - t0 });
};
