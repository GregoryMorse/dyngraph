# Native guarded lookup: acceptance scope

This model description acquires proof credit only with a passing
`R11_native_backend_lookup_audit_receipt.json`. Candidate screening alone is
insufficient.

The five lookup modules extend the accepted common-word physical-stack
adapter, using the same shared RAM, auxiliary registers, RAM-selected native
loader and stored source interpreter. Each round executes a fuel guard and,
when needed, an active guard. A continuing round executes the packet-step
callback and compiled decrement. It writes a continuation tag in the existing
CPU register bank; the tag is tested by an actual literal instruction and
comparison. There is no reference lookup in the executable procedure.

The represented state is the existing physical-stack state, with temporary
address/value words existentially hidden. `Ready` says that this representation
and the ROM/directory/metadata cache hold. It contains no desired cost,
decrease or termination field. Termination follows from the proved strict
decrement of the actual fuel word read from RAM on continuing rounds.

`profile_refines` targets the existing `WordHashPhysicalLoops.lookup`,
preserving ROM, directory and metadata through the returned `Live` state.
Each round costs at most `native_callback_allowance + 79`, and the loop costs
at most that fixed factor times `visits(base, physical)`, including its final
guard round. `visits` is a proof-side reference count; it is not a runtime
input. The callback allowance is independent of data width.

Primitive units remain those of the accepted native stack model: finite
common-word register moves, loads/stores, arithmetic and comparisons, with
the previously counted RAM-selected loader and source interpreter. The Nat
writer is mathematical instrumentation, with no allocation or Lean-evaluation
latency claim.

The initialized auxiliary-state construction, native unlink and full
bank/erase/controller/Core/Step/initialized History substitution are still
required. Constructor/bootstrap/program construction, allocation/deallocation,
continuation ownership and lifetimes, simultaneous total RAM, graph expected
time and the final whole-source/CI/manuscript/artifact/referee/submission gates
remain open. This component result does not promote the typed finite-product
mean to an expected whole-update theorem.
