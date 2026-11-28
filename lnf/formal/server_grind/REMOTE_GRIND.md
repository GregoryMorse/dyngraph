# Retired LNF server session (2026-11-28)

The completed LNF server workspaces, `lnf` tmux session, exclusive process scope
and owned launcher were removed at the user's request. Both authorized servers
were checked for leftovers. Completed proofs, migration evidence and the final
recovered checkpoint remain local; see `checkins/20261128_cleanup.json`.
The local STOP marker and disabled watcher entry point remain in place.

The instructions below are historical. Recreating a research worker requires
a new explicit request.

## Historical session instructions

The authenticated Codex worker ran on morse@157.181.172.78 in tmux `lnf`.
Attach with `ssh -t 157.181.172.78 "tmux attach -t lnf"`. Detach with Ctrl-b d.
The session has one window, `agent`, containing Codex. The server captures checkpoints after agent turns; local retrieval occurs only on explicit user request. No local background pull runs.

The native persistent Goal reads `LNF_SERVER_GOAL.md`: finish the reducible
paper first, then the irreducible paper, with every original completion gate.
Any necessary correction is explicit and preserves the `lnf-baseline` tag.
Current partial results do not constitute either fully verified paper.

Approvals are `never` with `workspace-write`, and the shared Codex daemon is
disabled. Codex, Lean, Git and the controller share MemoryMax=7,500,000,000 bytes
(kernel readback 7,499,997,184), swap zero, and at most 64 tasks/threads. Lean uses one compiler thread, Tokio one and Rayon two threads. CPU quotas are not delegated on this host.
The task-private `rg` wrapper defaults to two search threads; this avoids a
128-core automatic search pool exhausting the 64-task budget.
The thread settings limit parallelism.

A trusted project Stop hook saves a Git snapshot after every agent turn,
then returns as soon as that immutable capture is acknowledged. The controller
audits the fixed snapshot outside the model turn. The agent can continue proof
edits; focused builds serialize with the independent audit.
Snapshots are exported even when unfinished code fails verification.
`lnf-snapshot` identifies the latest saved state; `lnf-verified` advances only
when the preserved full Lean/source/axiom/ledger checks pass. Verification is
read-only except compiler output directories, with network disabled.
A 15-minute timer captures WIP without starting redundant full Lean audits.
Exact immutable proof/compiler/dependency identities can reuse sealed kernel
axiom output; the unchanged admission/root/axiom/source/inventory checks still run.
Changed proofs invalidate reuse; unverified WIP never advances lnf-verified.
Request files never send a Codex message
or pause its native Goal. Original checker code, prior proofs and audit roots
are protected; changed paper/algorithm inputs require correction provenance.

Only after an explicit user request, from `lnf/formal` on Windows fetch the latest passing checkpoint:

```powershell
python tools/memory_exec.py --stats .lake/pull_lnf_memory.json -- python server_grind/pull.py
```

Add `--fresh` to request and wait for a new audit, `--snapshot` to fetch WIP,
or `--status` to inspect the controller. All pulls land in
`.lake/server_grind/checkpoints/<checkpoint>/repo`, never over the active tree.
Git bundles and artifact archives are immutable and SHA-256 checked. Passing
pulls also match every audited source, claim ledger, baseline guard and prior
audit root. The local memory limiter must remain enabled. Windows privilege
setup can require running the command through Codex's elevated tool permission.

To request a checkpoint from another shell without affecting the Goal:

```sh
ssh 157.181.172.78 /usr/bin/python3 /home/morse/codex-lnf-formal-20261006-source-repair-trace/control/request_checkpoint.py --job /home/morse/codex-lnf-formal-20261006-source-repair-trace --reason manual-checkpoint --wait
```

The repository, private pinned Lean, control scripts, exports and verification
workspace are under `/home/morse/codex-lnf-formal-20261006-source-repair-trace`.
Control scripts are outside the model's writable workspace. No credentials or
unrelated project files are transferred. Nothing is published or merged into
the user's active local work automatically. Do not reuse .79.

Automatic local checkpoint retrieval was removed on2026-10-21 at the user's
direction. `watch.py` is disabled and `.lake/server_grind/STOP` remains in place.
Do not install, start, restore or schedule watchers, scrapers or polling jobs.
Use the bounded manual command only when explicitly requested. Existing
checkpoint files and historical pull logs are preserved.

The Stop hook records this exact native Codex session ID in
`control/session.json`. If only the agent pane exits, run
`python3 control/restart.py` from the isolated remote job to recover that pane.
If the whole tmux session is gone, use `setup.py --launch`. The launcher resumes
the recorded ID automatically. It never
uses `resume --last`. If a human paused the Goal, use `/goal resume` in the TUI.
Existing tmux sessions are never replaced by the launcher.

Compiler children inherit four-CPU affinity so automatic runtime pools stay within the task budget. The interactive launcher uses four-CPU affinity.

Compiler artifacts remain in verified compressed archives by default; add `--extract-artifacts` to unpack them. Repeated pulls recheck the existing checkout against the immutable report, so edited or corrupted local sources fail validation.

This installation requires its code-mode tool host; it stays enabled. The
hash-guarded adapter lowers the two compiler `-j4` flags to `-j1`, suppresses
repeated cached/root output and installs the documented immutable kernel-audit
cache. Frozen verifier files and every admission/root/axiom/source/resource
constraint remain intact. Cache identity and output hashes are checked before
reuse; the controller workspace is outside the model's writable sandbox.

The LNF launcher pins GPT-6.1-Sol medium reasoning and standard service, disables
Fast and memories (both generation and injection), compacts automatically at
120000 tokens and limits tool output to 3000 tokens. It preserves the exact
session, native Goal, memory cgroup and single tmux window. The execution card
is server_grind/EFFICIENT_PROOF_LOOP.md; it replaces repeated paper/ledger reading
with a short current proof handoff and explicit lemma/tactic steps.

On restart the controller marks old request files as already seen, so it does not compete with Codex tool-host initialization. New Stop events and explicit user requests still trigger immediate checkpoints.

Reading checkpoint status from another shell with `pull.py --status` does not interrupt the Goal. Sending a new message in the Codex pane can pause its Goal; use `/goal resume` after the reply to continue the same objective.
