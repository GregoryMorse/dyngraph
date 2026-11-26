# Shared source family and literal execution-stage primitives

This development extends `R11_common_run_audit_receipt.json`. It does not close
the common-word/RAM card, expected suffix-time theorem, or either paper goal.

## Actual source family

`WordHashCommonSource` relates ABI and caller source shapes to their actual
compiled lengths and scratch requirements. `WordHashCommonFamily` enumerates
49 forms: the 27 bank kernels, 16 caller/frame/lifecycle forms, cursor and erase
tail blocks, and both setup/refresh destinations. The family uses the actual
source definitions referenced by the preparation-inclusive backend. The caller
forms include initialization, metadata, normalization, counter, dual, entry,
save/restore, argument, return, and commit bodies.

The code and scratch capacities are constructed finite sums over that inventory.
Every entry's compiled length, scratch, and control-address fit are proved.
All entries use ONE layout and common-word format at a given data width, rather
than choose a word width separately for each call. Its common width is
`2*d + 7*C + S + 108`, its private interval has `6*C + S + 84` cells, and its
width is bounded by `(2 + 7*C + S + 108)*d` when `d > 0`. Here `C` and `S` are
fixed family constants, independent of `d`, graph size, and incoming state.

This proves capacity for a shared transient invocation area. It does not prove
a persistently placed global code catalogue, the outer controller's code and
continuations, source construction storage, or simultaneous physical ownership.
The call-site review documents the enumerated source aliases; closure of the
whole backend execution under this family remains part of its composition.

## Primitive model and exact procedure

`WordHashCommonPrimitive` supplies a finite bank of eleven common-word CPU
registers and shared RAM. Its language executes literal loads, moves, RAM
loads/stores, word arithmetic, bitwise AND, and conditional comparisons. The
trace is produced by the executing procedure, with an erasure theorem and a
proved bound. There is no dictionary-lookup, height, or desired-cost field.

One event is one word-RAM literal/move, load/store, add/multiply/AND/subtract,
or comparison/conditional branch. Saturating subtraction explicitly emits a
comparison and then either a zero load or subtraction in its non-underflow
branch: TWO events, not one. `subtract_execution` proves the output and trace
together. Word overflow/masking follows the prior common-word definitions.
These are conventional word-RAM units, not CPython instructions, allocations,
wall-clock latency, or a verification of a hardware processor's ISA.

`WordHashCommonBootstrap.program` implements the EXISTING encoded interpreter.
It loads the RAM PC, reconstructs six field addresses with common-word
multiply/add/literal/load primitives, performs eleven numeric dispatch tests,
and executes the selected memory/word operations. It does not call the typed
ROM or evaluator. Its RAM output equals `WordHashCommonCode.step` for every
input RAM and CPU bank, including arbitrary encoded words. The actual trace
has at most 71 events. The header's 44 events and the remaining branch costs
are counted in this same model.

The bootstrap program is a fixed primitive-language program with layout-dependent
word literals. Its language semantics and trace are checked; physical placement
and generation of this bootstrap code/literals are not included in the trace
bound. That preparation and its memory are obligations of the full machine
refinement, alongside the source/image allocator. Eleven CPU word registers are
explicit, but their constant size does not prove the entire RAM bound.

## Stored loop and compiled invocation

`WordHashCommonPrimitiveLoop` implements the existing stored-control loop with
primitive programs. It preserves the old fuel in a CPU register across the
decoded instruction, then decrements and writes it back. Thus the RAM fuel
decreases even on arbitrary encoded memory. Stop/fuel checks execute seven
primitive loads/literals and one or two comparisons. An advance uses at most
78 events. A valid typed path of `n` instruction visits with enough fuel and
the stated stop therefore costs at most `87*n + 8` events. The profile's RAM
result equals the existing `WordHashCommonRun.run`, not a different reference
procedure with an assumed cost.

`WordHashCommonPrimitiveCall.ready_facts` instantiates the code/state/stop/fuel
invariants using the ACTUAL encoded image installation. `run_stage_correct_cost`
instantiates the path using the compiler's theorem and proves the same compiled
output together with at most `87 * selected_source_work + 8` primitive events.
The input is the prior pointwise state relation and the proved code fit; the
path/loaded-code invariant is constructed, not left as a desired-cost contract.

The counter covers the execution stage AFTER source/image preparation. Although
the definition uses the same `ready` image as the preceding semantic refinement,
the counter does NOT charge its compilation, installation, allocation, source
trees, or bootstrap-code construction. No whole-invocation cost or complete
backend/History bound is asserted on that basis.

## Remaining original obligations

- Charge actual preparation and allocation with literal common-word operations.
- Place the persistent family/bootstrap/controller code and continuations and
  instantiate a physical initializer and all live-memory ownership intervals.
- Translate the backend's direct control, ingress, frame, and stack operations;
  compose the SAME Core/Step/initialized History in that machine.
- Prove simultaneous total RAM, then transfer the typed/source fixed-edit mean
  to the complete physical work function. Preserve the data-width random law;
  widening the storage word does not silently change that distribution.
- Complete graph/adaptive/query/raw-world/prefix expected suffix coupling,
  ordinary BFS/LexBFS claims, whole-source/CI, public artifact and submission.

The receipt pins fresh current-component source builds, literal theorem types,
allowed transitive axioms and fresh combined kernel replay, using 384 pinned
cached project dependencies. This is not a fresh whole-project source rebuild
or an independent kernel implementation. Registration remains 7370. Python,
manuscripts, and performance tables are unchanged in this checkpoint.
