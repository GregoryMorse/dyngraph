# Native lookup candidates and bounded review

The accepted component checkpoint remains audit 453: 2,255 theorem checks
across 169 freshly compiled current modules and a 553-source closure, including
384 pinned cached dependencies. No lookup candidate is accepted by this note.
The registered project inventory remains 7,370 declarations; overlapping
component totals must not be added to it.

The 446–457 card was reviewed against all six original deliverables. It
verified native stack instructions, compiled lists and framed native calls
at 453. Complete native backend composition and simultaneous total RAM remain
open. The successor card is 458–469. Its purpose is further proof work, with
the same full targets, rather than paper-level closure by accumulation of
component counts.

Five candidate modules extend the accepted stack adapter:

1. `WordHashCommonBackendCore` relates the native shared RAM and auxiliary
   registers to the physical-stack state and identifies the actual stored
   fuel word.
2. `WordHashCommonBackendLookupStep` executes the RAM-selected packet-step
   callback followed by the compiled fuel decrement. Its reference state is
   the existing physical lookup step.
3. `WordHashCommonBackendGuard` executes actual source register loads,
   literal generation and common-word comparisons. It preserves represented
   RAM and the ROM/directory/metadata cache.
4. `WordHashCommonBackendLookupControl` executes fuel and active guards,
   the conditional step, and a continuation tag in the existing CPU register
   bank. The tag is tested by a literal instruction and actual comparison.
5. `WordHashCommonBackendLookup` repeats that round and sums its counted
   primitive operations. Termination is derived from the actual stored fuel
   decrement. The correctness target is the existing physical lookup.

`Ready` contains cache validity and existence of a represented physical state.
It contains no desired cost, decrease or termination field. Reference states
and witnesses occur in proofs; the runtime round executes native guards and
callbacks. The cost writer and termination measure are mathematical
instrumentation, with no allocation or machine-time claim for their Lean
evaluation.

The candidate per-round envelope is `native_callback_allowance + 79`; the
candidate whole-loop envelope multiplies this by the reference visit count,
including the terminal round. This is neither a graph-level expected bound
nor a total allocation bound. Incoming auxiliary-state construction,
unlink/bank/erase/controller substitution, SAME complete Core/Step/initialized
History composition, allocation/deallocation/lifetimes, simultaneous total
RAM, graph expectation and final manuscript/whole-source/CI/submission gates
remain required.

Entry sources and failed audit archives are immutable historical snapshots.
Passing a nonaccepting candidate screen earns no accepted theorem count.
Acceptance requires the complete fresh component rebuild, exact statement
and axiom checks, and fresh combined kernel replay under
`leanprover/lean4:v4.35.0-rc3`.
