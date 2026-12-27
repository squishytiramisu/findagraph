/**
 * Page-side handle for `synth_worker.js`. Each searcher runs one search at a time. The solver
 * call is synchronous inside the worker, so cancelling terminates the worker and
 * the next search starts a fresh one.
 */

import { SEARCHES } from './wasm_bridge.js';

/**
 * Make a searcher for one of the `SEARCHES`, with its own worker. Returns `{ run, cancel }`.
 */
export function createSearcher(type) {
  let worker = null;
  let activeJob = null;

  function discardWorker() {
    worker?.terminate();
    worker = null;
  }

  function solveOnPage(req) {
    const t0 = performance.now();
    const res = SEARCHES[type](req);
    return { res, elapsedMs: performance.now() - t0 };
  }

  /** Stop the running search, whose promise resolves to `null`. Returns whether one was running. */
  function cancel() {
    if (!activeJob) return false;
    const job = activeJob;
    activeJob = null;
    discardWorker();
    job.resolve(null);
    return true;
  }

  /**
   * Run a request in the worker. Resolves to `{ res, elapsedMs }`, or to
   * `null` when cancelled. If the browser cannot start the worker, the search runs
   * on the page instead.
   */
  function run(req) {
    cancel();
    return new Promise((resolve, reject) => {
      const job = { resolve };
      let started = false;

      const settle = (getOutcome) => {
        if (activeJob !== job) return;
        activeJob = null;
        try {
          resolve(getOutcome());
        } catch (ex) {
          reject(ex);
        }
      };
      const fallBack = (reason) => {
        if (activeJob !== job) return;
        console.warn(`Solver worker unavailable, searching on the page: ${reason}`);
        discardWorker();
        settle(() => solveOnPage(req));
      };

      activeJob = job;
      try {
        worker ??= new Worker(new URL('./synth_worker.js', import.meta.url), { type: 'module' });
      } catch (ex) {
        fallBack(ex);
        return;
      }

      worker.onmessage = ({ data }) => {
        if (data.type === 'started') {
          started = true;
        } else if (data.type === 'unavailable') {
          fallBack(data.error);
        } else {
          // A trapped WASM instance is not safe to reuse.
          if (data.crashed) discardWorker();
          settle(() => ({ res: data.res, elapsedMs: data.elapsedMs }));
        }
      };
      worker.onerror = (e) => {
        if (!started) {
          fallBack(e.message || 'worker failed to load');
          return;
        }
        discardWorker();
        settle(() => {
          throw new Error(e.message || 'Solver worker failed');
        });
      };
      worker.postMessage({ type, req });
    });
  }

  return { run, cancel };
}
