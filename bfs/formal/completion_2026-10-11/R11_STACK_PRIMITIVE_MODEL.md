# Executed stack primitive programs

`PhysicalStack.execute` now invokes `StackPrimitive.execute`, which runs the
compiled instruction on the current core and two finite temporary words. The
old direct instruction definition is a proof reference. `execute_erasure` and
`execute_eq_direct` establish equality; client proofs use that equality while
runtime execution continues through the primitive program.

The execution charge uses these abstract word-RAM units:

| Executed operation | Charge |
| --- | ---: |
| Source/register move, SP move, RAM load/store, saved-word move, immediate increment/decrement | 1 |
| Step dispatch and phase advance | 2 |
| Base comparison and conditional branch | 3 |
| Stop/return | 1 |
| Shared zero literal and two temporary-word initializations | 3 per instruction |
| WordProgram block | Its existing executed `InteriorStore.charged` charge |
| Instruction-list traversal | 2 per instruction, 1 at termination |

These are model operation counts, not measured Lean or Python latency. The units
need complete normalization with the paper's representation primitives before a
whole-update cost claim. Compilation/template construction, template lifetimes,
outer procedure control, and allocation costs are excluded from these charges.
No constant-time dictionary lookup is supplied as a primitive: WordProgram
blocks retain their existing body charge, and dictionary loop work remains a
separate composition obligation.

`instruction_work_bound` and `run_work_bound` bound executed charges by seven
times the existing instruction/list bounds. The public `PhysicalStack`
erasure/cost bridges identify the same instruction-list execution used by the
verified initialized History. `compiled_nodes` bounds only the shallow wrapper
by eight `Code` control nodes; atom/operand representations and nested
WordProgram bodies are not included. This is not a complete template
allocation/lifetime bound.

The migration batch now returns a tail worker's state with constant true
acceptance. `batch_equation` preserves the previous equation, and the existing
batch, schedule, Core, Step, History and stack guard proofs are rechecked under
this implementation.

Complete fixed control/program-phase placement, template construction and
lifetimes, whole-execution primitive charges, simultaneous total RAM, graph
instantiation, and the expected suffix-sensitive update theorem remain open.
