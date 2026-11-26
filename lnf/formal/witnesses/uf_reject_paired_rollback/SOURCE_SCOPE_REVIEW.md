# R01 turn243: actual dry call and alias-aware paired graph rollback

Exact claim: sourceUfDryCall_setFrame and dictionaryFrame lift existing
callee frames through the ACTUAL dispatch and fresh singleton seed allocation.
Every BEFORE typed native set/dictionary retains its heap object and owner.
sourceUfReject_graphRows_afterDryCall composes actual insertion DFS and the
complete dry wrapper, preserving both graph dictionaries, ALL original
referenced rows/reads/owners and derived current graph registries.

sourceUfReject_pairedGraphRollback composes actual paired add, insertion DFS,
complete SourceUfDryCallRun and SourceUfRejectGraphCleanupRun. Acceptance:
BOTH graph dictionaries equal their original objects; for EVERY original
reference in either dictionary the final read agrees and EVERY integer
membership equals the original. This is general native membership algebra,
not replay, and permits endpoint row aliases, x=y, non-endpoint aliases and
all four combinations of original membership. No separation premise added.
Conditional discards use independent recorded flags with BEFORE equivalences
to original successor/predecessor memberships. Their actual guard derivation
through snapshot/preamble was proved in sourceUfReject_fixedVertex_guardBinding;
composition of those original-phase domains into one public caller root is
still residual. Current graph registries and reads are derived, not supplied
as desired AFTER premises. No SourceOuterMemory or unchanged dry heap is used.

Proof: seed freshness frames preserve objects/owners. Existing source DFS
GraphPayloadFrame and graph registry expose all rows; actual dry-call frames
protect them. Existing native paired add membership formula and a new private
actual conditional-discard membership formula compose. A pointwise Boolean/
address/candidate case split proves general add/conditional-discard cancellation,
including shared receiver cases. The derived intermediate row frame transports
that formula, with graph dictionaries protected by actual non-set frames.

Domain: fixed-vertex edge updates in prepared, unapplied correction. Original
CallerGraphStorage, succ[x]/pred[y] references and original-membership-bound
flags; actual normal runs of add/DFS/dry/cleanup. It does not yet establish
that concrete rejection dispatch chooses these runs, or that the helper suffix
preserves this graph result. Native set enumeration or physical identity is
not claimed. Malformed/non-normal executions and totality are not certified.

Pinned Lean4.35.0-rc3 focused check passed on attempt3; one changed module,
351 exact cache hits. Attempts1/2 retained: explicit intermediate heap,
non-set constructor reduction, final equality type, and conditional function
application simplification were repaired. Four public roots/import/axiom-print
entries registered on partial snapshot_binding, with no status promotion.
Controller audit remains external. Focused original/prepared/frozen source
hashes and prepared preamble/candidate AST inputs match the prior product.
Recursive source-binding validation remains PENDING the PRIOR unchanged
256MiB failures (witnesses/uf_reject_guards); it was not rerun or bypassed.
No source/checker/limit changed and no new binding product is claimed.

Next exact lemma/tactic: sourceUfReject_restoreHelper_graphFrame. Induct the
actual helper restore prefix/row loops/forest links/loop suffix; use existing
native type and role disjointness frames to protect graph dictionaries/sets.
Compose with pairedGraphRollback and complete helper observations. Then bind
actual preamble flags, self.succ/self.pred, reject dispatch and cleanup/helper/
counter/return chronology. Original forest coverage/DSU role71, chronological
Jungle/graph/read/self/operand/semantic-node layout, full rejection/fallback/
rebuild, D1/D2, repair/caller, totality and physical/cost remain open. Both
papers and whole R01/D3/snapshot_binding incomplete. Audited witness and prior
proofs retained; correction prepared/unapplied; general_restoration_proved=false.
Persistent Goal active.
