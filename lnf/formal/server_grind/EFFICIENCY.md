# LNF agent efficiency

Current retrieval policy2026-10-21: fetch locally only on explicit user request.
The previous automatic local watcher was stopped and its entry point disabled.
Do not restore background polling. The tuning observations below are historical.

Applied 2026-10-09T14:49:28.241810+00:00, on the same .78 session and single lnf:agent window.

The live session is GPT-6.1-Sol at **medium** reasoning, standard/default service.
Fast and background memories are explicitly disabled, including memory generation
and injection. The model, authenticated session, native active Goal, code-mode
host and original proof/resource requirements are preserved. Global defaults for
unrelated sessions were not changed.

Automatic compaction starts at **120000 tokens**; tool output is capped at **3000**,
verbosity is low and reasoning summaries are off. Historical PROGRESS.md was
176841 bytes; its full contents are preserved in progress_history. The initial
operator handoff was 321 words, then the agent replaced it with its current
247-word audited handoff. It now reads this short state and the execution
card, exact claim and required declarations, rather than all papers/ledgers again.

The measured cumulative cached-input fraction before tuning was
**98.05%**. The latest sampled request has **73,285 input tokens**
(before tuning: 176,532), with **97.64% cached**. These are individual
observations, not a controlled cost benchmark. Preserve the same model/session,
stable instruction prefix and useful context; avoid frequent restarts, effort
changes or manual compaction. Prompt caching is managed by Codex; there is no
CLI setting that guarantees a 10x subscription discount. Raw counters do not
determine the subscription bill or cache-write charges.

The agent checks only affected targets after meaningful edits and reuses exact
compiled-module caches. Cached-module lines and thousands of root results are
kept out of routine tool output; full raw axiom evidence remains in the audit
log. Periodic captures save WIP without initiating additional Lean audits. The
Stop hook returns after the immutable source capture, then the controller owns
verification outside the model turn. No ordinary manual full audit or checkpoint
--wait, and no head/tail/ps babysitting loops. Original check.py, inventory.py,
scope.py and frozen tools are unchanged.

The controller may reuse sealed kernel/axiom output only when all Lean source,
compiler binary/library, compiled dependency artifacts and checker identities
match exactly. Output SHA is also checked, and reuse is restricted to the
immutable controller workspace. Changed proofs invalidate reuse. The original
admission, root/axiom, source and inventory checks still execute. WIP never
advances verified exports. All final whole-paper gates remain required.

Validation: nine bounded fixture checks passed, including source/library/artifact
and audit-output changes, refusal of reuse in the writable agent workspace and
the exact Stop capture acknowledgement. The first real optimized complete audit
passed: **3 modules compiled / 1056 exact cache hits**. It needed a fresh axiom
audit for the new proof batch and sealed it for subsequent exact reuse. No
unchanged proof module was recompiled. Kernel-output reuse itself was checked
with fixtures; no redundant live full audit was requested just to demonstrate it.

Latest imported checkpoint **31a620e9fed5**, exact Lean **4.35.0-rc3**,
**1060 sources / 8658 roots**, includes the UF rejection witness and finite
original-entry/parent/rank capture/restore dependencies. The agent has moved to
sourceUfInsertionCapture_savedValues. Whole caller restoration and both papers
remain incomplete. The corrected UF edition remains prepared/unapplied.

The pre-reload WIP source commit d2b3bc8f1f5a was saved and its 38696960-byte
streaming archive fetched locally with matching SHA. The reload helper's Git
packing failure was handled with that lower-memory route under the unchanged
limit, then normal exports resumed inside the worker cgroup. Old configs,
history, failure logs and source evidence are retained. Only the initial
operator PROGRESS handoff conflicted during import; it was backed up before
adopting the agent's newer concise audited handoff.

Local job peak this tuning run: **164646912 bytes**, through memory_exec.py;
the local 2 GB cap and shared mutex remain in force. The remote cap is still
7499997184 bytes, swap zero, task limit 64; last observation 1.45 GB,
no OOM/OOM kills. Automatic local pulls existed then and were removed2026-10-21. No extra
agent, service or tmux window was introduced; the same owned scope was reloaded.

See EFFICIENCY.json for measurements/provenance and EFFICIENT_PROOF_LOOP.md for
the exact lemma/tactic, context, verification and checkpoint procedure.
