# Repair-only candidate equality: kernel review

The current reducible manuscript's `lem:repair(b)` claims that every candidate
already equals the current offline loop after repair commit and demotions.
[RepairStageReview.lean](LNF/RepairStageReview.lean) refutes that intermediate
claim. This does not refute the full deletion caller: the source execution
reproducer shows that its subsequent reseeding releases the extra member.
The full caller is still a required Lean obligation.

## Checked configuration

The real vertices are `h,k,a,z,y`. The old real edges are
`h→k`, `k→a`, `a→y`, `k→z`, `z→y`, `y→k`, and `k→h`.
Delete exactly `a→y`. The old tree parents are
`h→NONE`, `k→h`, `a→k`, `z→k`, `y→a`; the current tree changes only
`y→z`. The moved region is exactly the old subtree `{y}`.

`IntervalTreeData.toJungle` derives spanning and exact ancestry from the
finite interval/parent tables. `oldValid`, `currentValid`,
`single_edge_deletion`, `deleted_tree_edge`, `moved_old_subtree`, `region`,
and `parents` check the configuration and update premises.

`oldInitialized` and `oldR123` derive the old state and all three invariants
from the actual initialization. `currentCollapse` and `currentHU` derive
successful current offline execution and reducibility. The outputs are not
assumptions.

## Checked execution and mismatch

The computed affected list is `[k]`; the actual candidate sequence is
`[y,k,z,k,h]`, including the repeat. `repairRunExact` proves equality with a
bounded evaluator whose generic refinement is checked in
[FiniteRepairExecution.lean](LNF/Reducible/FiniteRepairExecution.lean).
`repairSuccess` binds the returned result to the actual `rehangRepair`.

The returned records lift `y`, `a`, and `z` to `h`, then capture `[y,z]` at
`k`. No header is demoted. The last candidate `h` has empty seeds and retains
its inherited member `a`. `repair_header_a` checks the actual ordered commit's
header for `a` is `h`; `current_header_a` checks the full current oracle's
header for `a` is NONE.

`candidate_exactness_fails` proves candidate `h`'s entire family cannot equal
the current oracle's family. `repair_not_forest_exact` proves the intermediate
committed state fails current R1. Both are kernel proofs, with no admission,
custom axiom or unchecked execution.

## Checked edge contribution and insertion boundary

`extra_deleted_edge_certificate` applies the generic
`deletion_rehangRepair_extra_uses_deleted_edge` theorem to this actual witness.
It checks an old-real return inside the current `h` subtree, factoring through
the deleted `a` to `y` edge. The theorem derives this certificate for any
committed extra member under the exact deletion frame, primitive old forest,
D2, actual successful repair and an actual accepted current oracle. The new
oracle serves only to define an extra; core inherited return semantics need
neither current HU nor current oracle acceptance. No mixed old-real/current-
tree validity or correct intermediate forest is assumed.

For insertion, edge addition makes every inherited repair member current-
natural. The actual committed repair therefore has no extra oracle members
and satisfies full R2 under current HU. All current oracle type cases,
including retained old RED headers, and exact counts are also checked.
`insertion_rehangRepair_r2_r3` derives actual success and whole R2--R3 from
primitive old MaintainedInvariant, D2, current HU and an exact non-self
insertion whose target lies in the moved region. It does not assume a desired
repair result or new oracle acceptance.

These bounds do not supply missing-member completeness, full R1 or the
enclosing insertion and deletion caller proofs. The manuscript's literal
intermediate candidate equality remains false and under review.

## Current domination and type/count meaning also hold

`repair_r2_r3` derives whole current R2 and current oracle type/count meaning
for the actual committed witness by applying the generic deletion theorem
and identifying its derived result and oracle with the actual executions.
`repair_r2_r3_not_r1` combines these facts with failed current forest equality.
The mismatch concerns R1; domination, nesting, type meanings and counts all
hold for this example.

The generic proof in [DeletionDominance.lean](LNF/Reducible/DeletionDominance.lean)
derives current domination from the actual initial clearing. Old members have
a real-entry boundary, and lost-ancestry coverage prevents unaffected members
becoming separate current roots, so the changed virtual entry edges are
covered. No current HU is needed for clearing's inherited links. Actual
captures add current-natural keys under HU; all successful candidate orders,
repeats and the actual commit preserve whole current R2.

[DeletionRepairTypes.lean](LNF/Reducible/DeletionRepairTypes.lean) proves all
current oracle types. Unaffected old RED headers are outside moved and retain
a returning back source because the deleted edge targets moved. Its final
theorem derives actual repair success and full R2--R3 from primitive old
MaintainedInvariant, D2, current HU and the exact non-self deletion/moved-target
frame. It assumes neither new oracle acceptance nor a correct repair forest.
Full R1 and the complete caller contribution proofs remain open.

## Current member completeness and exact deletion verdict

`repair_no_missing` applies the generic current-oracle inclusion theorem to
the actual witness. `repair_complete_entries` checks full real predecessor
closure and all current back sources for its actual committed headers. The
repair mismatch is entirely retained extras, not lost current oracle members.

[RepairEntries.lean](LNF/Reducible/RepairEntries.lean) derives simultaneous
nonback predecessor closure, exact frozen-query source groups and all-family
monotonicity from actual successful captures and the primitive nonback boundary
derived by deletion clearing. Per-header current back sources
survive all later stages, even with late descendants and repeated candidates.
After final back coverage, complete real predecessor closure is derived.

[DeletionCompleteness.lean](LNF/Reducible/DeletionCompleteness.lean) supplies
that complete back coverage for the computed A/K, using the actual omitted-
header guard and retained old noncandidate members. Every current natural
member is included in the actual ordered commit, with no current HU, accepted
new oracle or correct repaired forest premise. Successful deletion repair
proves current HU from complete real entry closure and current virtual entry
ancestry; its Some/None verdict is exactly HU/non-HU. The existing upper bound
still identifies every extra's return through the deleted edge.

Full caller R1 must now prove that reseeding/release removes every such extra
and preserves the included current members. The literal candidate equality
and its tree-case proof uses remain under review until those source arguments
are corrected and the complete driver proofs are checked.

## Frozen deletion queries and stale contribution locality

[DeletionCache.lean](LNF/Reducible/DeletionCache.lean) gives a source helper
model for cached hits, uncached checked climbs and memoization of all checked
vertices. Every memoized key has the returned frozen-h answer. A local write
that stops the same query before and after preserves the entire climb and
parent-traversal count. The h/newHead source guards and stopped/cached
representatives license writes to an enclosing ancestor of h or NONE; finite
locally justified assignment traces preserve original answers and caches.
Strict ranks are a separately proved earlier-parent condition. The complete
computed caller still must establish all those local premises.

[DeletionContributions.lean](LNF/Reducible/DeletionContributions.lean) strengthens
the stale boundary using first/last deleted-edge occurrences. Each extra has
a current prefix to x and current suffix from y inside its current header
subtree. Its header is y or belongs to both actual current-oracle and repair
header chains of y. No extra has header x: x's actual repair family is exactly
current-natural, without an HU or accepted current oracle premise.
`extra_on_target_chain` and `source_family_exact` apply these generic proofs
to the actual kernel witness. These facts localize the caller's remaining
membership work; they do not prove its dispatcher, shortcut, release or costs.

## Surviving bypasses and executable source sweeps

[DeletionBypass.lean](LNF/Reducible/DeletionBypass.lean) replaces each deleted-
edge occurrence by a real current local bypass. It derives exact repair
membership at that header. Current x-to-y DFS ancestry supplies bypasses at
every relevant header, even after rehang, so simultaneous repaired families
and headers are exact. Under the framed nonself deletion into moved, actual
success derives current acceptance and full repair R1--R3 in this case.
This does not establish the full source dispatcher/caller.

[DeletionSweep.lean](LNF/Reducible/DeletionSweep.lean) now models the source
inner sweep's exact current predecessor filters, frozen queries, h/newHead
guards, visited exclusions, writes and pending-set erases. It derives the
seeded shape and natural representatives, preserves ranks and all original
queries/caches, and freezes every possible enclosing-chain header entry.
Every legal pop order terminates, without revisiting a captured key. Its
canonical executable terminates without a fuel cap and has an actual legal
run ending with an empty queue. Legal prefix lengths are bounded by the
registered vertex count. Pending identity and current returns for every
visited parent entry are checked. On an actual enclosing header chain, no
transitive membership is added and full current R2 is preserved.

The literal all/any ancestor shortcut derives current-natural guarded pending
representatives from seeded current-return witnesses; it assumes no completed
surviving closure. The initial seeded sweep is connected to the actual repair
commit and its actual frozen helper. This still leaves full contracted-group
and quotient closure, dispatcher/initial-pending guards, dissolution and type
meaning, complete outer ascent/release and all-and-only surviving membership,
shortcut group/cost meaning, and concrete execution/cost refinement. The
source equality review and both incomplete paper gates remain unchanged.

## Remaining source and proof work

The empty-seed/full-static-body induction in `lem:repair` and its insertion
and deletion tree-case uses need a precise repair/caller edge-contribution
invariant. Final per-operation oracle tests cannot establish the false
intermediate equality. The positive clearing, commit, validation, type/count
and deletion noncandidate-family results remain valid.

The complete deletion reseeding/release program and insertion enclosing
extension must still prove full current R1–R3. The existing Python reproducer
is [evidence/repair_candidate_deletion.py](evidence/repair_candidate_deletion.py);
its outputs and source fingerprints are in the adjacent JSON file. Python
full-caller agreement for this example is evidence, not its Lean proof.

Both paper completion gates remain incomplete. The goal is active and the
irreducible-specific job remains gated behind full reducible completion.
