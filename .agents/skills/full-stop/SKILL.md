---
name: full-stop
description: >-
  Executes a well-scoped engineering task end-to-end—minimal implementation,
  direct runtime/test proof, read-only adversarial diff review, and PR prep—
  stopping right before merge for human sign-off. Activate when the user says
  "full stop" or wants to run the autonomous build-verify-review loop safely.
---

# Full-Stop Workflow

Runs the autonomous implementation and verification loop end-to-end, **pausing right before merge** for final human sign-off.

## Steps

1. **Isolate & Scope**
   - Confirm you are on a feature branch (create one if on the default branch). Leave unrelated working-tree changes untouched.
   - Restate the exact goal and what is *out of scope* in 1–2 sentences. Do not write a large upfront spec file.

2. **Minimal Implementation**
   - Make the **smallest change** that completely solves the stated issue.
   - Prefer deleting or narrowing code over adding helpers, wrappers, or speculative options.

3. **Direct Proof (Every Changed Line)**
   - For bug fixes: reproduce before and after the change.
   - Run the project's relevant typecheck, lint, and tests (from `AGENTS.md`).
   - For UI/runtime changes: verify the real running app (e.g., dev server + browser/Playwright check, console errors clean).
   - Delete temporary repro tests/scripts unless they pass the repository's permanent test bar.

4. **Adversarial Diff Review**
   - Inspect `git diff` against the base branch in a fresh read-only review pass (use a different model family when available).
   - Focus strictly on: correctness, security, concurrency, data loss, and unnecessary bloat.
   - Verify every finding against source code before editing. Fix real blockers minimally and re-prove; rebut false positives with `file:line` evidence; decline nits in one line.
   - If fixes meaningfully grow the diff beyond scope, **stop and ask the user**.

5. **PR Prep & Stop**
   - Summarize: (1) problem & minimal fix, (2) exact verification evidence, (3) permanent tests kept (*none* is fine), (4) review findings addressed or dismissed.
   - Open a non-draft PR (if working with a remote & `gh` is available) or present the ready-to-review diff.
   - **Stop before merging.** Hand back to the user for final approval.
