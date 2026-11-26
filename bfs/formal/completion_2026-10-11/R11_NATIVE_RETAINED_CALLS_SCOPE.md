# Retained-limit native refresh and bank calls

Acceptance requires the matching complete audit receipt and passing validator.
The three-module/35-declaration candidate extends accepted539/2701 to2736
combined checks,240 current component modules,624-source closure and384 pinned
cached dependencies. All237 predecessor sources remain byte-identical. A
candidate screen supplies no accepted credit; exact types, allowed axioms and
fresh combined kernel replay including imports must pass on Lean4.35.0-rc3.
Four declarations factor result assembly and limit preservation for arbitrary
callee results; they add no logical coverage or runtime work to the original31.

RetainedRefresh saves the actual argument.live register into the existing56th
CPU word. Its embedding is derived from the native source load. It composes
refresh with restoration, including6 save operations,206 preparation operations,
474+2*allowance front operations, and6 restore operations. It uses the current
four counters; it does not bootstrap them from an old frame. A reusable held
variant preserves the limit word and charges refresh+restoration without
repeating the initial save. Its input embedding invariant is established by
the entry save, rather than assuming correctness of a future result.

RetainedPut and RetainedUnlink compose that reusable refresh/restore with the
existing actual native call, its204-operation argument/incoming preparation,
its explicit body charge, and12 operations recording the actual returned
nodeTag/fuel pair into selected counters. Entry wrappers include the initial
6-operation save and derive the reusable invariant from it. The private limit
word is preserved across calls: re-saving argument.live after put would capture
the overwritten value rather than the enclosing limit. Put carries its actual
payload-address embedding through refresh; unlink establishes initialized zero
depth. Existing cache/core representation, current counter representation and
7<2^dataWidth remain explicit premises. Initial private-word correctness and
InputRep are not premises of the entry wrappers.

Targets are literal compositions of PhysicalBank.refresh, argument restoration,
PhysicalBank.put/unlink and returned-counter assignments. Equality to the
enclosing PhysicalControl/PhysicalSchedule branch remains unproved. In
particular, unlink is one stage of erase, not a complete erase implementation.
Real enclosing graph limit/frame/key/scratch source binding, protected stack
calls, plant/close, controller branches, Core/Step/initialized History,
code/cache/control/continuation construction and allocation/lifetimes,
simultaneous total RAM and expected graph time remain open. Selected primitive
counts exclude allocation and Python latency. No Python or runtime tables
change here. Full R06/R11, whole-project source/CI and submission gates remain.
