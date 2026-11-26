# R01 turn242: UF dry-extension set and graph frames

Exact claim and acceptance: sourceUfDryRunExtend_setFrame protects heap value
and owner of EVERY originally typed native set through the actual dry extension.
No address nonalias is assumed: fresh body/work allocation derives separation.
DSU compression attribute writes, set pop, predecessor scan and recursive loop
are handled by induction over actual source runs. Only body/work sets mutate.

sourceUfReject_graphRows_afterDry composes the existing actual insertion DFS
GraphPayloadFrame with the new set frame and existing dictionary frame. Both
graph dictionaries and EVERY original dictionary-referenced row/read/owner are
preserved through DFS and dry extension, including non-endpoint and aliased
rows. Its BEFORE domain is CallerGraphStorage at the insertion phase. It does
not assume unchanged AFTER state, reads or storage. sourceUfReject_insertedStorage
derives that phase storage from original maintained storage, predecessor graph
registry, parent/type/self ownership and exclusions, lp typing/difference,
forest ownership and actual capture/registration/edge runs. This reuses the
existing capture history, registration frames and native edge storage theorem.
No SourceOuterMemory premise or new source-run constructor is introduced.

Pinned Lean4.35.0-rc3 focused build passed: one changed module, 350 exact cache
hits. First attempt failed only on an unresolved implicit work-set address;
the explicit constructor binder fixes it. All three roots/import/axiom-print
entries are registered on partial snapshot_binding, without status promotion.
Controller full audit remains external. Source hashes and focused prepared
preamble/candidate AST binding inputs match the existing product. Recursive
source-binding validation remains explicitly pending the PREVIOUS unchanged
256MiB failures (retained under witnesses/uf_reject_guards); no repeated
recursive check, limit increase, bypass or live new binding is claimed.

Exact next lemma/tactic: first lift set/dictionary protection through the
actual SourceUfDryCallRun wrapper, then sourceUfReject_pairedGraphRollback.
Compose actual paired insertion, recorded membership flags and conditional
cleanup with sourceUfReject_nativeRowRollback, quantifying every row. Address
successor/predecessor row aliasing explicitly; derive any needed separation
from chronological legal-history layout. Preserve extensional set semantics:
no list enumeration equality or physical identity is implied by rollback.

Self.succ/self.pred receiver binding, cleanup/helper/counter/return order and
concrete reject dispatch remain open; reuse whole-helper observations. Original
forest coverage/DSU role71 and chronological Jungle/graph/read/self/operand/
semantic-node address layout remain open. General rejection/fallback/rebuild,
D1/D2, repair/caller, totality, physical/cost and both papers remain incomplete.
UF witness/prior proofs unchanged; correction prepared/unapplied and
 general_restoration_proved=false. Persistent full-paper Goal remains active.
