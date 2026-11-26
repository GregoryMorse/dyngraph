# Physical lookup profile: checked at 757

Six public modules and 16 new named statements passed Lean 4.35.0-rc3.
They compiled against 842 exact public dependency source/object pairs. All
519 named development statement types and allowed axioms were checked again;
the resulting dependency closure has 848 modules. This is component
source/type/axiom evidence. Final fresh whole-source/imported-kernel acceptance
and whole-paper verification remain open. Counts are not additive with the
registered proof inventory or accepted backend inventory.

| Module | Statements | Checked result |
| --- | ---: | --- |
| CPUControlLiteral | 3 | Actual original tag/next literal writes preserve bank/core/Cache and cost at most 8 operations. The actual continuation-tag comparison, including the compiler comparison prefix, costs at most 13 and selects the original Boolean. |
| CPULookupRound | 4 | The original fuel and active guards, same compiled lookup step, tag writes and tag test compose. Entry representations derive every intermediate invariant. Advance costs at most native allowance plus 665; a complete round at most allowance plus 678. A continuing round strictly decreases the actual fuel word read from RAM. |
| CPUFuelLoop | 2 | A generic fuel-recursive profile satisfies its exact round equation, which uniquely determines the result and operation sum. |
| CPUFuelLoopRefinement | 1 | Generic loop induction transfers a proved one-round relation, flag and charge through that recurrence. The concrete use supplies all these premises from the checked physical round. |
| CPULookupLoop | 4 | The whole physical profile preserves a final full-bank/core/Cache witness for the same `PhysicalLoops.lookup` result. Its charge is at most `(native allowance + 678) * BackendLookup.visits`. These same original visits are at most initial finite-word fuel plus one. Installation adds the actual 85 register-bank writes. |
| CPULookupEquation | 2 | Concrete equation and uniqueness instances establish the original lookup recurrence, including state, branch choice and accumulated operation count. |

The loop has no arbitrary iteration cutoff and does not execute a reference
fallback. Its runtime state contains physical RAM/state and erased `Ready`
proofs. The generic decrease premise is instantiated by
`CPULookupRound.round_decreases`; the generic refinement premises are supplied
by `CPULookupRound.ready` and the existing exact physical-lookup/visit equations.
No desired cost, output or readiness invariant remains an input contract of
the concrete lookup theorem. Initial bank/CoreRep/Cache premises are retained.
The callback follows its actual restored prestate; no counterfactual raw-memory
trajectory equality is asserted.

Attempts 751–756 are retained with their exact input/result archives. Branch
equalities factored the round proof without changing its runtime definitions.
At 755 the recursive wrapper was explicitly factored through a generic
fuel-recursive function to avoid kernel recursion depth. The concrete equation
and uniqueness proofs establish the exact original recurrence from 751.
At 757 a generic refinement induction similarly replaced only the proof of
the original `profile_refines` statement. All original theorem headers and
all other runtime definitions are preserved. The validator pins the changed
wrapper to its explicitly reviewed 755 bytes and each added helper to its
first source archive. No accepted proof source or receipt was relabeled.
Resource, recursion and linter limits were not increased.

This establishes a physical **profile** composition. State-only execution and
erasure of the cost/event writer remain to be supplied at the target,
callback, guard, round and lookup levels. Host recursive control has not yet
been realized as finite stored controller/code. Source construction and
ownership, allocation/deallocation, enclosing lifetimes, simultaneous RAM,
the enclosing whole Core/Step/initialized History, graph expected time,
ordinary BFS, both manuscripts and final source/imported-kernel/CI/public
pin/referee/Palomar gates remain open. No Python implementation, manuscript,
benchmark or paper-table source changed.

`R11_public_component_757/validation.json` independently reconciles the exact
archives, all named types/allowed axioms, review pins, unchanged definitions
and original theorem headers, and source/object cache lineage.
`R11_lookup_loop_progress_757.json` records the completed scope and exclusions.
Both six-attempt reviews, 746–751 and 752–757, retain all six full deliverables
and close zero full deliverables. The active successor is 758–763, beginning
with state-only erasure, the same visit-charge transfer and query preparation.
No remote job remains. The full goal remains active.
