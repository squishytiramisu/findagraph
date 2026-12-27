/**
 * Module worker that evaluates properties of one graph at a time with the Rust WASM engine.
 *   { type: 'init', module }  starts the engine from its compiled module, without a reply
 *   { type: 'load', graph6 }  replies  { type: 'idle' }, or { type: 'unavailable', error }
 *   { type: 'eval', jobs }    replies  { type: 'value', job, value } for each job in turn, then
 *                             { type: 'idle' }, which comes early if the jobs take long, or
 *                             { type: 'failed', error } about the first job without a value
 */

import { getWasmError, initWasm, wasmEvalJob, wasmLoadGraph } from './wasm_bridge.js';

/** No further job of a request is started after this long, so that other workers can take them. */
const REQUEST_BUDGET_MS = 5;

let ready = null;

/** Returns the error, or null. */
function evaluate(jobs) {
  const start = performance.now();
  for (const job of jobs) {
    const res = wasmEvalJob(job);
    if (!res.ok) return res.error;
    self.postMessage({ type: 'value', job, value: res.value });
    if (performance.now() - start > REQUEST_BUDGET_MS) break;
  }
  return null;
}

self.onmessage = async ({ data }) => {
  if (data.type === 'init') {
    ready = initWasm(data.module);
    return;
  }
  const loading = data.type === 'load';
  let error;
  try {
    if (!(await ready)) error = getWasmError();
    else error = loading ? wasmLoadGraph(data.graph6).error : evaluate(data.jobs);
  } catch (ex) {
    error = ex instanceof Error ? ex.message : String(ex);
  }
  if (!error) self.postMessage({ type: 'idle' });
  else self.postMessage({ type: loading ? 'unavailable' : 'failed', error });
};
