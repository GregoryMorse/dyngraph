# Actual callback continuation and finite sequences:718

Nine new statements in two modules passed under Lean4.35.0-rc3. The actual
restore/native-call/commit procedure preserves canonical logical typed-state
representation and Cache, physical typed-state representation and Cache, and
the full85-register bank/outside-memory relation. Physical mask readiness is
derived from the actual committed mask and its unchanged bank cell. No
post-call readiness field is assumed.

The sequence procedure executes that same staged callback for each entry and
sums its observed charges. Induction derives readiness at every step and a
bound of list length times NativeCall.allowance+55. The logical poststate
observer is the lift of the actual call result on restored physical memory;
no equality to another raw-memory trajectory is claimed.

CURRENT_NATIVE_CHARGE_EXTENSION_718.json and its independently checked
validation pin the exact sources/results. Both new modules were compiled;
64 exact source/object pairs from715 were reused. All372 literal theorem
types and allowed axioms were checked. Attempts716/717 are preserved with
their exact failed sources and compiler diagnostics;718 changes only proof
elaboration and declaration transparency, with identical runtime definitions,
theorem headers, targets and quotas. No recursion/resource limit was raised.

This closes the callback-only continuation component. The next target is
actual backend programs with interleaved reads, captures, branches, primitive
blocks and callbacks, including the existing unit-cost shifts. Whole
Core/Step/initialized-History physical composition, actual address safety,
finite code/continuations and cold construction, allocation/lifetimes and
total simultaneous RAM, graph expected time, ordinary BFS and all final
fresh-source/imported-kernel/CI/public-artifact/referee/Palomar gates remain.
This development screen adds zero final-audit credit; accepted641/3383 and
the registered7370/2316 inventory are unchanged and not additive with372.
The Python implementation, manuscripts and performance tables did not change.
