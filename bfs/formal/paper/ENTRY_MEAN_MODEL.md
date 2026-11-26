# Actual suffix entry, finite domains and paper-parameter mean

Necessary D2 / S04.expectation and S01.model dependency of
`LEX:thm:complexity`, `LEX:complexity:probability`, `LEX:lem:aux` and
`LEX:lem:levels`. Exact acceptance requires `ENTRY_MEAN_ACCEPTED.json`;
declarations or compiler progress alone are not acceptance.

`PaperActiveSuffixEntry.context` names the exact pre-suffix expressions in
the existing active update: stored graph edit, stored head correction,
deferred-rank call, its returned suffix and position map, and the old stored
cutoff. This record is a proof observation of those calls. The algorithm does
not allocate a second context or run those calls again for verification.

`derive` starts with the OLD `CircularCore.Model`, old represented graph and
the ordinary valid non-inert edit conditions. It calls the accepted rank
correctness/refinement theorem on the internally edited adjacency rows.
The canonical restored position map is a ghost correctness reference;
runtime retains the deferred position map used by `PaperActiveStored`.
`DeferredPrefix.write_flag` derives that this pending map sees exactly the
old retained cut. No prefix copy or supplied new position invariant is used.

The actual stored head is related to the valid reference head through the
existing head-correction theorem, including its insertion/deletion cases.
Head parent-view and settled-level facts are transported through the derived
cut predicate. The full suffix `Ready` invariant, root visibility, valid
reference tree and shortest distances are conclusions. `Established` is an
output proposition of this theorem; its fields are not assumptions of `derive`.

The distance bound follows from earliest parents strictly preceding their
children: their level recurrence gives `level i <= i`, and shortest distance
is at most this realized walk length. Thus every output distance plus one is
at most the registered universe size. Every suffix pop lies in the old
remaining set `U`, with no repetition, so its actual stored outgoing-row
volume is at most `|U| + sum_{v in U} outdegree_new(v)`. Both facts are derived,
not visit budgets or desired asymptotic hypotheses.

`word_domains` derives suffix vertex, level-increment and cutoff ranges from
finite registered-label and universe-size ranges. `phase_mean` combines
these established source facts with suffixmean 08 and normalizes its actual
unconditioned retained-seed mean to the paper's remaining-set/degree terms.
It retains the exact phase output and represented returned dictionary states.
Dictionary internals, both stored-row traversals and scratch erases are paid.

This remains a PHASE theorem. Its old physical table family represents the
state at the suffix call. Showing that the earlier executed rank/head clients
produce this family, charging the OTHER active/cached clients, and composing
initialized per-update/history expectations remain D2/D3. Old phase table
representations, live record/load margins, handle frontiers and closed stored
fields are still explicit. Global handle/load/address instantiation and
simultaneous model space remain D4. These are not replaced by a total-cost
contract, new host-language verification or a requirement to encode every
caller in another backend. Whole-paper verification stays open.

Acceptance `entrymean_04` checks 531 modules / 2,843 declarations, including
eight new public results. All original theorem statements and observation/
proposition definitions are byte-preserved from submission one. Four bounded
submissions repaired projection/function aliases and proof normalization.
The computed context is generalized only AFTER its semantic facts are proved,
retaining equality to the actual call expressions; this avoids evaluating
the whole pseudocode inside elementary arithmetic. One bounded elaboration
allowance changes no algorithmic premise, memory quota or theorem target.
