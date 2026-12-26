/**
 * Module worker that evaluates properties of one graph at a time with the Rust WASM engine.
 *   { type: 'load', graph6 }  replies  { type: 'loaded' }
 *   { type: 'eval', job }     replies  { type: 'value', value }
 * Either can reply { type: 'failed', error }, or { type: 'unavailable', error } when the WASM
 * engine cannot start.
 */

import { getWasmError, initWasm, wasmEvalJob, wasmLoadGraph } from './wasm_bridge.js';

const ready = initWasm();

self.onmessage = async ({ data }) => {
  if (!(await ready)) {
    self.postMessage({ type: 'unavailable', error: getWasmError() });
    return;
  }
  let res;
  try {
    res = data.type === 'load' ? wasmLoadGraph(data.graph6) : wasmEvalJob(data.job);
  } catch (ex) {
    res = { ok: false, error: ex instanceof Error ? ex.message : String(ex) };
  }
  if (!res.ok) self.postMessage({ type: 'failed', error: res.error });
  else if (data.type === 'load') self.postMessage({ type: 'loaded' });
  else self.postMessage({ type: 'value', value: res.value });
};
