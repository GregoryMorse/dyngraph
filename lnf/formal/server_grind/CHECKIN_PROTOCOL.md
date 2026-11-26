# LNF operator check-ins

The user revoked automatic budget stops on 2026-10-11. Continue the same full
reducible-first proof Goal until actual completion or the user's manual pause.
The 32 milestones describe dependencies and acceptance; their turn counts are
passive history. Preserve the current medium reasoning, standard service, Fast
and memories off, resource limits, proof standards and original completion gates.

## Open, exit, update and recover

On the server, run `lnf` to open the existing session or recreate a missing/dead
one. It targets only `lnf:agent` and the saved LNF conversation UUID. A live pane
is attached rather than killed. The CLI version is recorded at startup, with no
hard-coded release requirement; the Lean 4.35.0-rc3 proof pin remains mandatory.

To upgrade cleanly:

1. If proof work is running, use `/goal pause` and wait for the paused response
   and turn-source checkpoint.
2. Enter `/exit` in Codex. The same pane now presents a normal recovery shell.
3. Run `lnf update` in that shell. The updater uses the existing capped launcher
   and starts no proof turn.
4. Run `lnf` to reopen the saved conversation using the installed CLI.
5. If asked "Resume paused goal?", choose **Leave paused** to preserve the hold,
   or **Resume goal** only when ready to spend tokens again.

To leave work running, press **Ctrl+B**, release, then **d** to detach.
If a legacy pane says "Pane is dead", detach the same way and run `lnf` from
the server shell; the helper respawns that dead pane. If the whole session was
deleted, the same command recreates it. Ctrl+B then x deletes a pane; deleting
the last pane removes its tmux session, while repository files and Codex history
remain on disk. No `respawn-pane -k` command is needed in the normal workflow.

`lnf status` reports the managed pane and scope. An active scope means the CLI
and checkpoint controller exist; the native Goal may still be paused.
The 2026-10-17 recovery tested `/exit` returning a live shell and `lnf` restoring
the same paused conversation in the same pane under Codex 0.163.0.

## Operator check-in procedure

Checkpoint retrieval is **manual only**, as clarified by the user on2026-10-21.
Fetch only when explicitly requested in the active turn. Never start, install,
schedule or restore a background local watcher, scraper, polling loop or automatic
pull. A status, recovery or cleanup request alone does not authorize retrieval.
The STOP marker is retained and watch.py is a disabled compatibility entry point.

Routine check-ins inspect the existing tmux pane, controller status, short
PROGRESS, trusted hook/policy identities and immutable exports. Fetch and pin a
successful checkpoint, integrate through the original conflict and audit checks,
then record named gaps closed and exact remaining scope. Keep historical proofs
and operator-document backups. Do not rerun unchanged Lean targets locally.

Do not send a status or reassurance message into an active proof session.
Read-only observation and checkpoint retrieval do not need interactive input.
Update the durable handoff only when a substantive proof-direction change is
needed. Normal queued input can suppress Goal continuation, and interruptions
can pause the Goal; instructions saying "continue" do not set its native state.

If interactive steering is indispensable, deliver it once, confirm it has been
consumed, and inspect native Goal state after that turn finishes. Under the
user's existing continuous-work authorization, resume an unintended operator
pause after steering, then verify an automatic Goal-triggered proof turn starts
with no queued follow-up left. A pre-steering resume or an active spinner is
insufficient. Do not leave a final steering message pending after the last resume.
Do not restart the CLI or replace the warm session for routine check-ins.

Preserve an explicit manual user pause. Do not install a background auto-resume
loop or infer authorization to override usage, safety or resource stops. Remove
obsolete allowance-only review gates without deleting history. A real external
blocker must be documented exactly; mathematical difficulty or partial proof
scope alone is not a reason to stop while meaningful independent work remains.

The Stop hook captures every turn, and the controller owns full audits outside
model turns. That server-side capture does not authorize local retrieval.
There is no automatic local watcher. These mechanisms must never send
Goal-pause commands. Check original whole-paper completion gates and
closure scope, rather than presenting module/root growth as paper completion.

Incident from the first continuous-work check-in: the operator resumed before
queuing a final instruction and confirmed activity while that input was still
queued. That did not establish continuation after the queued user turn. The
exact native pause event was not retained in the inspected rollout. The next
check-in found budget pauses disabled, matching deployed hooks, unbounded Goal
budget and many automatic substantive proof turns. Preserve this distinction
between confirmed facts and the likely interactive sequencing explanation.

Official lifecycle documentation:
https://developers.openai.com/cookbook/examples/codex/using_goals_in_codex

## Independent local proof branches

The2026-10-22 integration is a real three-way content merge; see
../MERGE_20261022_REVIEW.md. Its verification_report.json certifies the combined
local/server tree. Future explicit retrievals must preserve independent sources,
merge registries/claims by field and audit the combined snapshot. Exact-snapshot
import tools may correctly refuse this branch; never weaken their guards or
replace local ledgers/reports to make them pass. Preserve both sides first.
