/**
 * Page-side handle for `props_worker.js`. Each evaluator spreads the properties of one graph over
 * a few workers, which stay alive between graphs. An evaluation cannot be interrupted from inside,
 * so one that exceeds its time limit has its worker terminated and replaced.
 */

import { getWasmModule } from './wasm_bridge.js';

/** Jobs that return a list of eigenvalues instead of a property value. */
export const SPECTRUM_JOBS = Object.freeze({
  adjacency: 'spectrum:adjacency',
  laplacian: 'spectrum:laplacian',
});

const POOL_SIZE = Math.max(1, Math.min(3, (navigator.hardwareConcurrency || 2) - 1));
const TIME_LIMIT_MS = 3000;
const SPECTRUM_TIME_LIMIT_MS = 10000;

/** How long a worker may take to finish its last evaluation once the page shows another graph. */
const OUTDATED_LIMIT_MS = 50;

/**
 * Jobs sent to a worker at once. Most take microseconds on a small graph, much less than waiting
 * for a reply to each.
 */
const BATCH_SIZE = 16;

/** Once a worker has been silent for this long, the jobs behind its current one go elsewhere. */
const BATCH_PATIENCE_MS = 25;

/** Workers are not kept after graphs this large, because WASM memory never shrinks. */
const MAX_KEPT_TEXT = 100000;

const timeLimit = (job) =>
  Object.values(SPECTRUM_JOBS).includes(job) ? SPECTRUM_TIME_LIMIT_MS : TIME_LIMIT_MS;

/**
 * Make an evaluator with its own workers. Returns `evaluate(graph, jobs, callbacks)`.
 */
export function createEvaluator(poolSize = POOL_SIZE) {
  /**
   * The workers. `run` is the evaluation whose graph the worker holds, `busy` is whether it still has
   * to report that it is idle, `tasks` is what it has been asked and not yet answered (empty while
   * loading) and `timer` limits how long it may stay silent.
   */
  const slots = new Set();

  /** The evaluation in progress: `{ graph, queue, onResult, onUnavailable }`. */
  let current = null;

  /**
   * Evaluate `jobs` (property names and `SPECTRUM_JOBS`) on a graph, `{ graph6 }` or
   * `{ structure }`, in order, instead of whatever was being evaluated before. The engine must have
   * started on the page.
   *
   * `onResult(job, status, value)` gets status 'done', 'slow' (time limit reached) or 'failed'. It
   * can be called twice for a job, with the same value.
   * `onUnavailable(error)` is called at most once, if the engine cannot run in a worker; no further
   * results follow. Returns `{ add(jobs), retry(job) }`: `add` evaluates more jobs before those that
   * wait, and `retry` evaluates a job without a time limit.
   */
  function evaluate(graph, jobs, { onResult, onUnavailable }) {
    const queue = jobs.map((job) => ({ job, limit: timeLimit(job) }));
    const run = { graph, queue, onResult, onUnavailable };
    for (const slot of slots) {
      // One that is already outdated keeps its deadline, so that quick edits do not postpone it.
      // Loading a graph has no deadline, so that quick edits do not keep restarting new workers.
      if (slot.tasks.length > 0 && slot.run === current) setLimit(slot, OUTDATED_LIMIT_MS);
    }
    current = run;
    fillPool();

    return {
      add(more) {
        if (run !== current) return;
        queue.unshift(...more.map((job) => ({ job, limit: timeLimit(job) })));
        fillPool();
      },
      retry(job) {
        if (run !== current) return;
        queue.unshift({ job, limit: Infinity });
        fillPool();
        // Retries wait for a free worker unless every worker is itself on an unlimited retry.
        if (queue.length > 0 && [...slots].every((slot) => slot.tasks[0]?.limit === Infinity)) addSlot();
      },
    };
  }

  function release(slot) {
    clearTimeout(slot.timer);
    slot.worker.terminate();
    slots.delete(slot);
  }

  /** Replace the worker if it stays silent for `ms`. */
  function setLimit(slot, ms) {
    clearTimeout(slot.timer);
    if (ms === Infinity) return;
    slot.timer = setTimeout(() => {
      release(slot);
      settleFirst(slot, 'slow');
      fillPool();
    }, ms);
  }

  /** Give up on the task that the worker is at, and return those behind it to the queue. */
  function settleFirst(slot, status) {
    if (slot.run !== current) return;
    const [first, ...rest] = slot.tasks;
    slot.tasks = [];
    current.queue.unshift(...rest);
    if (first) current.onResult(first.job, status);
  }

  /** Time the task that the worker is at. */
  function watch(slot) {
    const limit = slot.tasks[0]?.limit ?? TIME_LIMIT_MS;
    if (slot.tasks.length < 2) {
      setLimit(slot, limit);
      return;
    }
    clearTimeout(slot.timer);
    slot.timer = setTimeout(() => {
      current.queue.unshift(...slot.tasks.splice(1));
      setLimit(slot, limit - BATCH_PATIENCE_MS);
      fillPool();
    }, BATCH_PATIENCE_MS);
  }

  function post(slot, message) {
    slot.busy = true;
    slot.worker.postMessage(message);
  }

  /** Give an idle worker its next piece of work, if there is any. */
  function runNext(slot) {
    const { graph, queue } = current;
    if (queue.length === 0) {
      if (slots.size > poolSize || (graph.graph6 ?? graph.structure).length > MAX_KEPT_TEXT) release(slot);
      return;
    }
    if (slot.run !== current) {
      slot.run = current;
      post(slot, { type: 'load', graph });
      return;
    }
    // Only jobs with the usual limit share a request.
    const others = queue.findIndex((task) => task.limit !== TIME_LIMIT_MS);
    const usual = others === -1 ? queue.length : others;
    slot.tasks = queue.splice(0, Math.max(1, Math.min(BATCH_SIZE, usual)));
    post(slot, { type: 'eval', jobs: slot.tasks.map((task) => task.job) });
    watch(slot);
  }

  function unavailable(error) {
    for (const slot of slots) release(slot);
    current.queue.length = 0;
    current.onUnavailable(error);
  }

  function onReply(slot, data) {
    if (!slots.has(slot)) return;
    const upToDate = slot.run === current;
    if (data.type === 'value') {
      if (!upToDate) return;
      slot.tasks = slot.tasks.filter((task) => task.job !== data.job);
      // It may have been returned to the queue just before this reply arrived.
      const queued = current.queue.findIndex((task) => task.job === data.job);
      if (queued !== -1) current.queue.splice(queued, 1);
      watch(slot);
      current.onResult(data.job, 'done', data.value);
      return;
    }
    clearTimeout(slot.timer);
    slot.busy = false;
    if (data.type === 'unavailable') {
      unavailable(data.error);
      return;
    }
    if (data.type === 'failed') {
      // A trapped WASM instance is not safe to reuse.
      release(slot);
      settleFirst(slot, 'failed');
    } else {
      if (upToDate) current.queue.unshift(...slot.tasks);
      slot.tasks = [];
    }
    fillPool();
  }

  function addSlot() {
    const worker = new Worker(new URL('./props_worker.js', import.meta.url), { type: 'module' });
    const slot = { worker, run: null, busy: false, tasks: [], timer: 0 };
    slots.add(slot);
    worker.onmessage = ({ data }) => onReply(slot, data);
    worker.onerror = (e) => {
      if (slots.has(slot)) unavailable(e.message || 'worker failed to load');
    };
    worker.postMessage({ type: 'init', module: getWasmModule() });
    runNext(slot);
  }

  function fillPool() {
    for (const slot of slots) if (!slot.busy) runNext(slot);
    const target = Math.min(poolSize, slots.size + current.queue.length);
    while (slots.size < target) addSlot();
  }

  return evaluate;
}
