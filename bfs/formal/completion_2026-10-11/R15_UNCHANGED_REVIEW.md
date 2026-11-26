# Ordinary BFS: every unchanged insertion-guard branch

Update: full evidence was retrieved under the user's 2026-10-29
clarification and independently reconciled. `R15_unchanged_audit_receipt.json`
accepts all12 statements/19 fresh sources/types/allowed axioms/kernel.
The exact compiler, kernel and quota evidence is archived in
`R15_unchanged_audit`. The earlier pending-evidence account below is
historical. The semantic endpoint uses normalized zero-based ranks;
Python/common-store positions are one-based. A source-level legacy
simulation is not claimed. Shared-pipeline one-based primitive reads are
covered separately by the new stored-projection compiler checks.

The 12 statements in `R15_unchanged_candidates/ArxivBFSUnchangedInsertion.lean`
compiled with warnings as errors on Lean 4.35.0-rc3. Attempt 1 diagnosed a
simplifier warning, a missing natural-number reflexivity step and an
unavailable tactic. Attempt 2 diagnosed one remaining unused simplifier
argument. Attempt 3 passed. Every exact source and log is preserved;
theorem headers were unchanged by the repairs.

The independent `.111` audit reports a fresh build of all 19 component
sources, checks of all 12 literal types/allowed axiom lists, and a passing
fresh bundled-kernel replay including imports. It took 115.51 seconds and
peaked at 296,435,712 bytes under the unchanged 8 GB/no-swap cap. The saved
status observation is not the full audit archive. Full sources, logs and
result evidence still require authorized retrieval and independent local
reconciliation before a component acceptance receipt is issued.

| Result | Exact mathematical scope |
| --- | --- |
| `find_insert_first`, `first_unchanged` | An inserted predecessor no earlier than the selected old predecessor leaves the earliest-parent map unchanged; root parents remain absent. |
| `three_point` | The same BFS order retains its three-point characterization when that old-predecessor condition holds. |
| `relaxation`, `reach_inside`, `walk_lower` | The guard's nonshortening condition preserves the reachable set and supplies an actual lower bound on every new graph walk. |
| `insertion_correct` | The same complete valid BFS view, parent map and actual shortest distances remain valid. |
| `guard_conditions` | The executed short-circuit guard returning unchanged derives both nonshortening and retained old-predecessor rank. This includes equal-distance parent-index rejection and the root-head case. |
| `unchanged_correct` | Every unchanged guard return preserves the same valid view and earliest-parent choice, composing the earlier unreachable-tail theorem when needed. |

The endpoint explicitly assumes an old valid BFS view, old earliest
parents, and stored level/parent/index maps matching that view and its
actual list indices. It derives the updated view; it does not assume one.
Actual initialization and preservation of those map invariants, Python
interpreter/heap refinement, every repair loop, termination, runtime,
total simultaneous RAM, full R15 and whole-paper verification remain open.
The public 7,370-declaration inventory and accepted backend 641/3,383 are
unchanged; these component counts are separate and overlapping.

Next: retrieve `r15_unchanged_remote_01` with its explicit-retrieval argument
once specifically requested; inspect and pin all source/type/axiom/kernel,
quota and terminal evidence, then issue a narrowly scoped component
receipt. `BFS:11` remains incomplete until the actual stored-state
obligation is discharged. Dictionary-cost audit 685 is a separate blocked
archive; its failed source remains unchanged. No runtime or manuscript
source changed, so runtime tables need no regeneration for this proof.
