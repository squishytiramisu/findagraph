/**
 * Page-side handle for `props_worker.js`. Spreads the properties of one graph over a few workers.
 * An evaluation cannot be interrupted from inside, so one that exceeds its time limit has its
 * worker terminated and replaced.
 */

/** Jobs that return a list of eigenvalues instead of a property value. */
export const SPECTRUM_JOBS = Object.freeze({
  adjacency: 'spectrum:adjacency',
  laplacian: 'spectrum:laplacian',
});

const POOL_SIZE = Math.max(1, Math.min(3, (navigator.hardwareConcurrency || 2) - 1));
const TIME_LIMIT_MS = 3000;
const SPECTRUM_TIME_LIMIT_MS = 10000;

const timeLimit = (job) =>
  Object.values(SPECTRUM_JOBS).includes(job) ? SPECTRUM_TIME_LIMIT_MS : TIME_LIMIT_MS;

/**
 * Evaluate `jobs` (property ids and `SPECTRUM_JOBS`) on a graph, in order.
 *
 * `onResult(job, status, value)` gets status 'done', 'slow' (time limit reached) or 'failed'.
 * `onUnavailable(error)` is called at most once, if the WASM engine cannot run in a worker; no
 * further results follow. Returns `{ cancel(), retry(job) }`, where `retry` has no time limit.
 */
export function evaluateInBackground(graph6, jobs, { onResult, onUnavailable }) {
  const queue = jobs.map((job) => ({ job, limit: timeLimit(job) }));
  const slots = new Set();
  let cancelled = false;

  function cancel() {
    cancelled = true;
    for (const slot of slots) release(slot);
  }

  function release(slot) {
    clearTimeout(slot.timer);
    slot.worker.terminate();
    slots.delete(slot);
  }

  function finish(slot, status, value) {
    clearTimeout(slot.timer);
    const { job } = slot.task;
    slot.task = null;
    onResult(job, status, value);
  }

  function runNext(slot) {
    const task = queue.shift();
    if (!task) {
      release(slot);
      return;
    }
    slot.task = task;
    if (task.limit !== Infinity) {
      slot.timer = setTimeout(() => {
        release(slot);
        finish(slot, 'slow');
        fillPool();
      }, task.limit);
    }
    slot.worker.postMessage({ type: 'eval', job: task.job });
  }

  function unavailable(error) {
    if (cancelled) return;
    cancel();
    onUnavailable(error);
  }

  function addSlot() {
    let worker;
    try {
      worker = new Worker(new URL('./props_worker.js', import.meta.url), { type: 'module' });
    } catch (ex) {
      unavailable(ex instanceof Error ? ex.message : String(ex));
      return;
    }
    const slot = { worker, task: null, timer: 0 };
    slots.add(slot);
    worker.onmessage = ({ data }) => {
      if (!slots.has(slot)) return;
      if (data.type === 'value') {
        finish(slot, 'done', data.value);
        if (!cancelled) runNext(slot);
      } else if (data.type === 'loaded') {
        runNext(slot);
      } else if (slot.task) {
        // A trapped WASM instance is not safe to reuse.
        release(slot);
        finish(slot, 'failed');
        fillPool();
      } else {
        unavailable(data.error);
      }
    };
    worker.onerror = (e) => {
      if (slots.has(slot)) unavailable(e.message || 'worker failed to load');
    };
    worker.postMessage({ type: 'load', graph6 });
  }

  function fillPool() {
    const target = Math.min(POOL_SIZE, slots.size + queue.length);
    while (!cancelled && slots.size < target) addSlot();
  }

  function retry(job) {
    queue.unshift({ job, limit: Infinity });
    // Retries wait for a free worker unless every worker is itself on an unlimited retry.
    if (slots.size < POOL_SIZE || [...slots].every((slot) => slot.task?.limit === Infinity)) addSlot();
  }

  fillPool();
  return { cancel, retry };
}
