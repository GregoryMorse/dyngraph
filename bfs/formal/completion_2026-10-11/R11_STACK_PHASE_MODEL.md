# Fixed finite-word stack control

The new admitted instruction path uses `WordHashStackPhase.run`: a tail
worker with one finite-word phase counter, initially six, and the existing
two temporary words. It reads the current instruction's operands directly.
It does not call `StackPrimitive.compile`, build a `Code` wrapper, or allocate
a word tape. The six instruction kinds have fixed phase tables. Unused
phases are explicit no-ops. A pop at the base returns early.

The same shared heap, SP, saved words, cursor and visible register bank are
used. `execute_erasure` proves equality to the previous direct instruction
semantics. `PhysicalStack.execute` calls this worker, and the same initialized
History and SP/address guards are recompiled against that definition.

The worker needs the literal six to fit in a word. `PhysicalHistory.Layout`
already requires fourteen to fit. Its `phase_word_fits` and
`stack_instruction_phase` lemmas discharge the requirement for admitted
histories. For other widths the public definition retains the previous
primitive-program path. The new complete local charge theorem applies to
the wide path; it does not charge compilation in that narrow fallback.
Width is a fixed machine configuration parameter. The guard specializes
the model to that configuration; computing an arbitrary-precision power at
runtime is not a word-RAM primitive supplied by this model.

| Model charge | Units |
| --- | ---: |
| Temporary/phase initialization and specialized entry | 6 per instruction |
| Zero-phase test and return | 4 |
| Nonzero phase, including an early pop return | 64 |
| Nested WordProgram execution | Additional existing `InteriorStore.charged` value |
| Instruction-list traversal | 2 per instruction, 1 at termination |

Sixty-four is a conservative fixed word-RAM dispatch allowance. It includes
the instruction-tag selection, phase selection/tests, halt selection and
base comparison/branch, operand or register-location selection, at most one
non-WordProgram primitive, phase decrement/literal conversion, and tail
transfer. Each table has at most six phase alternatives. Fixed code is
read-only; no runtime control-tree construction is being given a zero cost.
These are abstract machine operation units, not measurements of Lean
evaluation, CPython allocation, or latency. The constant 512 in the bound is
deliberately loose and is not a benchmark result.

The profile follows the same phase, halt decisions, core states and heap
updates. Its erasure and instruction/list bounds are proved. The old factor
seven `StackPrimitive` charge remains a reference-model charge; it is not the
current phase worker's complete execution charge. The new public bridges
identify the current profile and the actual `PhysicalStack.run`.

This closes runtime construction of the shallow stack wrapper on the
admitted path. It does not encode or allocate the read-only instruction
operands, arbitrary source literals, nested WordProgram bodies or instruction
lists. It does not prove the simultaneous lifetime of caller controls and
all nested programs, placement of every outer control value, whole-update
primitive charges, total RAM, original-label graph/dictionary instantiation,
expected time, or refinement to the shipped Python implementation. Those
remain explicit ledger obligations. The wrapper uses three working words;
that fact alone is not a whole-procedure or whole-history space bound.
