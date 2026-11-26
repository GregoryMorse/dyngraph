# Current LNF proof handoff

Goal: both papers fully Lean verified, reducible first. Both completion flags
remain false. Exact claim: red:inline:snapshot_binding, prerequisite for D3;
whole caller scope and D3 remain partial.

Last immutable successful audit: 20261009T135532Z-a28486b6a8ae, Lean 4.35.0-rc3,
1054 source files / 8588 roots. SourceUfRejectionWitness and its 59 new roots
establish the finite source-value rollback failure in the documented native
enumeration domain. Source bindings and two actual Python replays are preserved.
UF_REJECTION_SCOPE_REVIEW.md states the limit: unrestricted physical/caller
restoration and totality are separate. The minimal corrected UF edition is
prepared_unapplied in CORRECTIONS.json; no general correctness promotion.

Current WIP: SourceUfLinkCapture, SourceUfLinkRestore and
SourceUfLinkRestoreBinding. Reuse existing snapshot/frame/DisjointSet/find
lemmas. The pre-reload source commit d2b3bc8f1f5a is archived and recovered locally;
these pending link modules are not included in the last global audited totals.

NEXT finite lemma: derive that the saved item/parent/rank tuples cover EVERY
original UF forest dictionary entry, not just a selected item. Use ordinary
BEFORE dictionary/item reads and actual capture-loop membership induction;
combine each saved tuple with the existing actual restore-write/read/frame
lemmas, retaining item identity and accounting for path compression. Acceptance:
for every original key, its same item has exactly its saved parent and rank.
Then bind the actual caller rollback sequence, new-node cleanup, saved DFS/loop
objects and all required ordered fields; review every affected whole clause.

Execution: read server_grind/EFFICIENT_PROOF_LOOP.md; medium reasoning, standard
service, no Fast/memories. One focused build after meaningful edits; never rerun
an unchanged passed target or full audit. Register roots/imports, update the
exact claims and this short handoff, then finish a coherent turn. The Stop hook
captures immutable WIP; the controller audits outside the model turn. Read its
result once at a natural boundary. Continue proof edits, no audit babysitting.

After this blocker, follow the minimal 17-field D3/snapshot closure path, then
D1/D2, repair/caller correctness, reducible cost/evidence and remaining scopes,
then irreducible. Keep source guards, all previous proofs/counterexamples and
ordinary BEFORE assumptions; no desired AFTER oracle/certificate. Historical
progress is preserved in progress_history/20261009_before_efficiency.md.
