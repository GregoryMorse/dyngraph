# Ordinary BFS non-tree deletion: accepted mathematical component

`ArxivBFSNonTreeDeletion.delete_nontree_correct` now proves that deleting
`x → y`, when `parent y ≠ some x`, preserves the **same** BFS order, parent
map and shortest-distance levels, including earliest-predecessor selection.
Its hypotheses are an old `ArxivBFSBridge.ValidView` and
`parent = ParentState.first E r order`. No repaired output is assumed.

The proof uses the actual `Dynamic.update false` adjacency edit and the
existing BFS three-point characterization. Surviving tree paths establish
reachability and shortest distances. Preservation of the earliest predecessor
establishes the retained order's three-point property. Root, absent-edge and
self-edge cases are covered by the quantified statement.

The 13 declarations are a single focused endpoint, not 13 completed paper claims.
Three local compiler checks preceded the fresh audit. All 17 project sources
were rebuilt with warnings as errors; 13 literal types and their allowed axioms
were checked; the bundled Lean kernel replayed the dependency closure afresh.
The successful server audit used 4.35.0-rc3, commit
`470d5ce1400764999581fd26d5d72b00d990b0f4`, in an 8 GB/no-swap cgroup.
It finished in 93.28 seconds. This checker uses Lean's kernel; it is not an
independently implemented proof kernel.

The earlier local audit timed out during its 180 second replay after successful
source/type/axiom checks. Its logs and quota evidence remain preserved, with
zero acceptance credit. The server audit is the accepted receipt.

| Ledger item | Current evidence | Remaining obligation |
|---|---|---|
| BFS:12 mathematical deletion clause | Fresh source/types/axioms/kernel receipt | Instantiate the old valid view and earliest parents from actual initialization and repairs |
| Manuscript I4 | Explicit earliest-parent invariant and mathematical argument | Prove its preservation in every actual update branch |
| R16 full gate | One independent endpoint checked; R15 prerequisite unmet | Full Appendix A.2, unreachable cleanup, termination and initialized mixed histories |
| Python state refinement | No formal credit from this component | Connect the real guard, adjacency mutation and maintained state |
| Runtime and total RAM | No credit from this component | Existing operation, probability and simultaneous-memory obligations |

## Why the added invariant matters

The independent six-vertex check uses order `[0,1,2,3,4,5]`, arcs
`0→1,0→2,0→3,1→4,2→5,3→4,3→5`, and chosen parents
`1,2,3↦0; 4,5↦3`. The old order is a BFS order; parents are graph-valid and
shortest, levels are contiguous, and chosen-parent indices are nondecreasing
within each level. Deleting the non-tree arc `1→4` retains the tree and exact
distances but violates three-point at indices `(2,4,5)`. The selected parent of 4
was not its earliest predecessor. Thus I1–I3 alone do not justify retaining the
order. This is a counterexample to an insufficient invariant, not evidence that
the shipped maintainer reaches that state or a counterexample to the new theorem.

Evidence: `R16_nontree_audit_receipt.json`, `R16_nontree_audit/`,
`R16_parent_invariant_counterexample.json`, and the independent receipt checks
in `verify_plan.py`. Global inventory 7370 and all original whole-paper targets
remain unchanged. No full R16 or whole-paper verification is claimed.
