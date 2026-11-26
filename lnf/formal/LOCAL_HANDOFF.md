> Current handoff, 2026-11-14, after module migration: this supersedes the historical
> continuation instructions below. Both papers' agreed mathematical scope is
> closed, and U3 passed: 1,955 Lean sources / 13,641 audited roots, both
> completion gates true under Lean 4.35.0-rc3. Do not restart the completed DFS
> or irreducible proof rounds. The migrated sources also passed the full guarded
> route: see current `STATUS.md` and `verify/reviews/migration/MIGRATION_LOG.md`.
>
> Checked module migration is complete: 1,918 active LNF modules, preserved
> signatures and selectors, and a fresh receipt for migrated hashes. Do not
> restart migration. The old migration handoff and legacy U3 receipt are history.
> Publication and Palomar readiness remain separate claims. Preserve all local
> work, frozen evidence and exact receipts.
> The server research Goal stays paused; automatic retrieval stays disabled.

> Active continuation instruction — 2026-10-23. This section supersedes the
> historical first-job and strict D3-before-D1 sequencing below. It authorizes
> local continuation only; the server Goal remains paused.

Continue both-paper formalization, **reducible first**, using the merged tree at
`e4700d77` as the audited baseline. Read current `PROGRESS.md`, `STATUS.md` and
`MERGE_20261022_REVIEW.md`. Preserve all local/server proofs and irreducible work;
do not replace the merged tree with a server snapshot. At this review there are
no new local LNF changes requiring a merge. Do not fetch or resume the server.

**The shared dynamic DFS backend is in scope.** Prove the dependencies of the
starred algorithms used by `dfs.py`: Yang et al., Algorithms 6–10 and their
required framework lemmas, including recursive-to-iterative refinement. Source:
https://www.vldb.org/pvldb/vol13/p142-yang.pdf . An unproved DFS dependency is work
to do, not a reason to refuse DFS or declare the entire project blocked.
Do not wait for exhaustive UF snapshot/physical details before working on D1.

Correct these distinctions before choosing the next lemma:

- `graph.py:337`: `isAncestor(u,t)` walks FROM `u`, seeking `t`: it means
  **t is an ancestor of u**, so graph search handles descendants of t. The
  opposite wording in the archived local D1 notes is wrong. Reuse
  `LNF/Reducible/SourceDfsTreeWalk.lean`; its orientation is already proved.
- Reducible D2 is change-summary/locality and D3 is unchanged-jungle behavior.
  Irreducible D2 is unchanged-jungle behavior, D3 is deletion locality, and D3'
  is insertion locality. Cite claim IDs and formulas, not bare D-numbers.
- `DfsFramework.lean` proves a conditional validity theorem. The program must
  still construct a well-formed output jungle, establish `FrameworkFacts` and
  actual tree-edge membership, and terminate. Do not assume a correct result
  jungle, wanted frame or framework certificate as the final backend premise.
- `Jungle Nat` is uninhabited; this is a representation issue, not a disproof of
  finite-graph DFS. Preserve the `NJungle`/`NConf` repair and non-vacuity witnesses.
  Use a finite active vertex carrier for the original Jungle interface and
  prove the correspondence with the irreducible representation where needed.

Work in this order, reusing existing modules rather than restarting:

1. State the finite-graph recursive insertion semantics, legal BEFORE invariant
   and exact target correctness theorem. Prove discovery/finish uniqueness,
   parent/interval/spanning and tree-edge invariants, window facts and termination;
   compose with `framework_no_forwardCross` / `Configuration.ofFramework`.
2. Prove the insertion explicit-stack simulation: frames represent recursive
   continuations, with matching visited state, timestamps, mutable window,
   current target preorder and child cursors. Account for actual Tree operations.
3. Do deletion and `locateNextTrigger`, including `vc`, `trigger`, `r`, return
   propagation and `pending_child`. Prove its stack simulation and termination.
4. Derive concrete change summaries and unchanged branches; instantiate the
   reducible contract and reuse those results for the irreducible contract.
   Close remaining caller/LNF joins, costs and paper-specific obligations.

Do not assume recursive and iterative Python helpers are equivalent merely from
their shape: insertion snapshots child lists while recursion can iterate live
lists; removal during iteration can skip entries. Prove agreement under reachable
invariants and compatible orders. If an exact statement fails, retain a finite
reachable witness, identify whether it refutes the model, source refinement or
paper claim, and develop a versioned minimal correction with explicit provenance.
Different valid DFS trees alone do not refute validity, but equality/refinement
claims must state exactly which observations and orders agree.

Keep genuine repair/release/UF/cost counterexamples and `CORRECTIONS.json` intact;
never prove a kernel-refuted original claim by strengthening away its witness.
Record the affected claim and continue independent proof work. An incomplete
lemma, model mismatch, local RAM failure and demonstrated false theorem are
different outcomes. The merged full audit already passed: 1,686 sources / 10,902
roots under Lean 4.35.0-rc3. Its local import-RAM blocker is historical.

Use medium reasoning, one focused verification job through `tools/memory_exec.py`,
and exact cache reuse. Do not repeatedly rebuild already checked modules or run
a full audit every turn. Resource failures leave verification pending for a
bounded authorized audit/CI; they are not mathematical counterexamples. Keep the
original checker, toolchain and resource guards. Register new roots, render
ledgers, and commit each coherent batch; preserve unrelated concurrent edits.
Report the exact new theorem, compiled evidence, remaining premises and next
lemma. Whole-row promotion still requires its full scope and the original audit.
The archived 70-source server WIP is separate from the verified tree; do not
import it blindly or make its naming collision a prerequisite for shared DFS.

The next deliverable is a concrete insertion-program invariant and its first
preservation theorem, not another general blocker report or an irreducible detour.

---

> Current-state update2026-10-22: this initial handoff is historical. The saved
> helper registration is already complete and the irreducible directory now exists.
> Read STATUS.md, PROGRESS.md and MERGE_20261022_REVIEW.md first; do not repeat
> its old first job. Preserve the paused server and manual-only retrieval.

# Local LNF formalization handoff — 2026-10-21

You are taking over this project as **Claude Sonnet5.5, medium reasoning**, one
agent, in `D:\Source\Repos\dyngraph` on Windows/PowerShell. The user wants both
LNF papers fully Lean verified, **reducible first, then irreducible**. Continue
actual proof work economically, using the existing development and ledgers.
Treat the user's invocation of this handoff as authorization for local proof
continuation. Do not resume or contact the paused Codex/server session.

Work **locally only** for this handoff. Do not SSH, fetch/sync checkpoints,
start remote work, install background tasks, or restore automatic retrieval.
No scraper, watcher, timer or background polling is authorized. Preserve
`.lake/server_grind/STOP`; `server_grind/watch.py` deliberately refuses to run.
Do not install local copies of the server controller, Stop hook or scheduler.
Use explicit Git commits as local checkpoints. Preserve unrelated work in this
shared repository, and do not push unless requested.

Read root `AGENTS.md`, `lnf/formal/AGENTS.md`, this handoff and the short
`lnf/formal/PROGRESS.md` first. The local workflow here supersedes the historical
server-only instructions in `server_grind/EFFICIENT_PROOF_LOOP.md`; its old next
lemma and server/model settings are not the current local task.

**Current baseline.** The last integrated full audit is
`20261018T023056Z-33e0a65532f4`, source commit
`33e0a65532f477b50e9581001cdc7a6906ef8cdd`: **1495 sources /9974 audited roots**.
It used `leanprover/lean4:v4.35.0-rc3`, compiler commit
`470d5ce1400764999581fd26d5d72b00d990b0f4`. All9611 prior roots and their axiom
sets were preserved. The local source/dependency/paper/ledger/checker identities
matched that immutable audit; this was not a fresh Windows Lean rebuild.

| Paper | Verified | Partial | Review | Open | Unfinished |
| --- | ---: | ---: | ---: | ---: | ---: |
| Reducible | 21 | 31 | 8 | 16 | 55 |
| Irreducible | 1 | 1 | 2 | 107 | 110 |

Both full-paper flags are false. R01 remains open. The32 milestones are a
dependency guide, not a turn budget; there is no automatic round-limit stop.
All eight Jungle invariants, including ancestry equivalence, now assemble on
the same actual root1 constructor/registration/edge-seed/native `order=None`
DFS-rebuild certificate. All17 restored outer reads/current memory are assembled
in the specified capture/probe/restore domain. These are qualified finite normal
source-run results, not universal legal-history or whole-paper correctness.

**Find the work.** Paths below are relative to the repository root.

| Path | Purpose |
| --- | --- |
| `lnf/formal/claims.json` | Authoritative187 exact obligations, roots, scope reviews and residuals; select only the current row. |
| `lnf/formal/STATEMENT_LEDGER.md` | Scope and requirements for closing an obligation. |
| `lnf/formal/REDUCIBLE_LEDGER.md`, `IRREDUCIBLE_LEDGER.md` | Generated human-readable76/111-row ledgers; do not read them wholesale each turn. |
| `lnf/formal/CLOSURE_QUEUE.json`, `CLOSURE_PLAN.md` | Complete remaining queue and dependency/closure plan; queue metadata can lag a WIP batch. |
| `lnf/formal/ROUND_PLAN.json`, `ROUND_PROGRESS.json` |32 milestone cards and passive history; cross-check claims.json before treating a card as complete. |
| `lnf/formal/STATUS.md`, `PROGRESS.md` | Last audit status and exact current frontier. References to a paused Goal describe the server, not a prohibition on this requested local continuation. |
| `lnf/formal/LNF/*.lean` | Shared formal foundations. |
| `lnf/formal/LNF/Reducible/*.lean` | Current concrete reducible/source refinement proofs. There is no separate irreducible directory yet. |
| `lnf/formal/LNF.lean`, `LNF/Audit.lean` | Public imports and explicit `#print axioms` registrations. |
| `lnf/formal/verification_report.json` | Last successful full audit: source hashes, roots/axioms, counts and paper flags. After edits it remains historical until another full audit passes. |
| `lnf/formal/source_*_binding.py`, `*_SOURCE_BINDING.json` | Source/AST/module/claim provenance and domain qualifications. Binding checks are separate from Lean compilation. |
| `lnf/formal/DFS_D3_REVIEW.md`, `UF_D3_CLOSURE_PATH.md`, `ROOT_LIST_LABELS_REVIEW.md` | Exact D3/snapshot/all17-read scope; search the relevant final section rather than loading the entire history. |
| `lnf/formal/CORRECTIONS.json`, `original_editions/`, `corrected/`, `witnesses/` | Versioned corrections, preserved originals, counterexamples and attempt evidence. |
| `lnf_paper/reducibleloopnestingforest.tex`, `irreducibleloopnestingforest.tex` | Actual manuscript inputs, with bibliography in the same directory. |
| `dfs.py`, `graph.py`, `lnf/lnf_*.py` | Concrete source being refined; frozen/bound inputs must not be casually edited. |
| `enum_paper/formal/` | Existing local dependency used by the Lean package; preserve other formalization work. |

The `lnf/DOM_*`, `dom_*.py` and dynamic-dominator research manuscripts/results
are separate unfinished research. Preserve them; do not mistake empirical
results for Lean proof or divert this LNF closure task into that research.

**First finite job: register the saved helper graph frame.** Start with claim
`red:inline:snapshot_binding`, with prerequisite/shared scope `red:inline:dfs_d3`.
Both remain partial. Everything needed is already local and committed under:

`lnf/formal/witnesses/uf_restore_graph_frames/`

Read `PAUSED_WIP.json`, `README.md`, `RECOVERED.json`,
`SourceUfRestoreGraphFrames.lean.md` and `full_audit_unregistered.log.md` there.
The archived source SHA256 is
`370371f8bf4242073d4dc38f52598a4180786ec3fecbb3fd22bf8f578c0b730c`.
It was saved from WIP `6a1ab0bf412578de330011ea9fbe952ec460ea00` and is
**outside the compiled source tree**, excluded from the verified totals.

The theorem is
`LNF.Reducible.DfsD3.sourceUfInsertionRestore_graphDictionaryFrame`.
Attempt4 compiled under the pinned Lean:1 module /353 exact cache hits.
The subsequent full audit also compiled it, then rejected its **unregistered
declaration**. This is not a saved Lean type error. It is also not full audit
success. The Windows cache may differ; let the local verifier validate reuse.

1. Preserve the baseline audit/report once before editing. Review the saved
   source and copy its exact bytes to
   `lnf/formal/LNF/Reducible/SourceUfRestoreGraphFrames.lean` when ready to work.
   Do not replace the working tree with the old WIP checkout.
2. Review its helper-entry premises and run one focused local check below.
   It imports `SourceUfRestoreSetFrames`. Reuse the existing proof; do not
   reconstruct it or repeat the unchanged counterexample experiments.
3. Before a full audit, add the public import to `LNF.lean`, its exact
   `#print axioms` line to `LNF/Audit.lean`, and the root/source evidence to the
   correct claims.json row. Preserve all existing roots; keep the whole claim
   partial. Render/check the ledgers after changing that row.
4. Complete the corresponding source binding and scope review honestly.
   Archived registration/validator `.py.md` files are **unexecuted drafts**:
   they contain server and `/tmp` paths, stale attempt3 wording and active-Goal
   assertions. Adapt deliberately to local inputs/actual attempt4 evidence;
   never execute them blindly. Earlier recursive binding validation failed at
   its256MiB limit. Preserve that failure; do not label binding complete from
   a narrower hash/AST check or weaken resource/original checker controls.

**Next proof:** `sourceUfReject_restoreHelper_graphFrame` (planned name).
Derive every helper-entry tuple/tree/succ/forest/ownership premise from the
actual original capture/registration/DFS/dry-run/cleanup history, then compose
the complete helper dictionary/set/owner frames with paired graph rollback.
Reuse `SourceUfRestoreSetFrames`, `SourceUfRejectGraphFrames` and
`SourceUfRejectPairedRollback`. In source order, bind actual preamble flags,
`self.succ`/`self.pred`, rejection dispatch, cleanup, helper, counter and return;
retain original forest coverage/DSU role71 and chronological
Jungle/graph/read/self/operand/semantic-node layout obligations. Derive
separation from BEFORE ownership and actual effects. Do not assume desired
AFTER contents, `SourceOuterMemory`, a correct final forest, an oracle or an
unexplained intermediate correctness certificate.

The original UF rejection counterexample remains valid: graph memberships can
roll back while DFS parent/timestamps change. Its correction in
`corrected/uf_rejection_v1/` is **prepared/unapplied**, not generally proved.
Preserve it and all other selector/repair/first-shortcut/cost counterexamples.
Finish whole caller rejection/fallback/rebuild and review whole D3/snapshot
coverage before any whole-row promotion. Then follow the existing reducible
R0–R7 dependencies (D1/D2, repair, drivers, termination, locality, source/backend,
cost/evidence), and only after reducible closure take the irreducible I0–I6 work.
Do not add unrelated runtime/allocator/API work without a necessary paper claim.

**Local verification.** Run from `D:\Source\Repos\dyngraph\lnf\formal`, one
verification process tree at a time, through the existing Windows guard:

```powershell
python tools/memory_exec.py --stats .lake/local_uf_graph_frame_memory.json -- python tools/verify_serial.py --target LNF.Reducible.SourceUfRestoreGraphFrames
```

This compiles the target and necessary dependencies, with identity-checked
cache reuse. It **does not** run the complete root/axiom/ledger audit. Logs and
target receipt are in `.lake/lean435_serial/`. Do not use the remote
`server_grind/verify.py` adapter, ordinary parallel Lake, or bare unguarded Lean.
The pinned local toolchain executable was found during handoff preparation;
the verifier itself checks the exact release and compiler commit.

After editing claims.json, use the existing renderer, not `--init` or a
blanket `--refresh` that might reset progress:

```powershell
python tools/memory_exec.py --stats .lake/local_ledger_render_memory.json -- python verify/inventory.py --render
python tools/memory_exec.py --stats .lake/local_inventory_memory.json -- python verify/inventory.py --check
```

At a coherent proof batch, before promoting a whole row, run the full unchanged
audit through the serial adapter. There is **no local background audit owner**:

```powershell
python tools/memory_exec.py --stats .lake/local_full_audit_memory.json -- python tools/verify_serial.py
```

It writes verification_report.json only on success. Compare all prior9974
root names and axiom sets with the preserved baseline. Never fabricate or
hand-edit a successful verification report. Full source/claim/paper/tool
identity, axiom/admission and inventory checks remain mandatory.

Completion requires the original full audits with their whole-paper gates:

```powershell
python tools/memory_exec.py --stats .lake/local_reducible_complete_memory.json -- python tools/verify_serial.py --require-complete reducible
python tools/memory_exec.py --stats .lake/local_all_complete_memory.json -- python tools/verify_serial.py --require-complete all
```

Run these only when the corresponding exact scopes are ready, not every turn.
No `sorry`, admissions, new axioms, `native_decide`, unsafe/extern execution,
kernel bypass, weaker statement, silent source correction or weakened guard.
Existing allowed core axioms are `propext`, `Classical.choice`, `Quot.sound`.
Passing support lemmas or increasing module/root counts does not close a row.

**Economy and checkpoints.** Medium reasoning, one agent, one finite claim gap
per turn. Read only the current row, relevant source and imported lemmas. Keep
PROGRESS.md around400 words; place long logs in files. Recheck only changed
targets/invalidated dependencies. At coherent batches use the full audit once;
do not repeatedly babysit/poll/recheck passed results. After three turns with
no named gap closed, change the tactic or split an indispensable lemma and
compose it; do not expand generic support without a concrete closure use.

Keep routine local work below2GB. The existing guard enforces1.25GB aggregate
commitment,350MB child working sets,4 children,96MB wrapper and a shared mutex.
Do not bypass quota failures, raise caps, create competing jobs or quietly
offload to a server. If capped local verification blocks, save the exact log,
separate that resource blocker from mathematical failure, work on independent
necessary clauses where possible, and report the limitation. Do not spend
proof rounds tuning memory. An initial focused check may need to build uncached
prerequisites; never falsify cache identities to avoid that work.

At every agent turn boundary: record exact clauses closed, commands/results,
verified versus WIP status, residuals and the next named lemma in PROGRESS.md;
checkpoint coherent repository-facing LNF work with a scoped Git commit.
Never stage unrelated work, ignore unfinished results or claim completion from
a commit alone. Keep caches/build outputs in ignored `.lake/`. No autonomous
retrieval, background jobs, server resume or push. Start with the saved helper
graph-frame registration above, then continue the actual proof toward closure.
