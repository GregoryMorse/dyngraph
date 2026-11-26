# Primitive traces and finite expression-register compilation

This is a substep of the open primitive-normalization and simultaneous-RAM card,
not its exit certificate. The audit receipt identifies the checked source version,
literal theorem types, transitive axioms and combined kernel replay. Predecessor
runtime definitions and Python are unchanged.

`WordHashFlatPrimitive` follows the current flat ABI and caller tree evaluators.
Its proof-only observers return the complete resulting word or store together
with an explicit list of abstract operations. Expression operands, reads,
arithmetic, RAM accesses, comparisons, branches, structural dispatch, continuation
and return actions appear in those lists. The output-erasure proofs follow the
actual expression operands, actual intermediate stores and actual selected branch.
The trace length lies between the existing executed count and eight times that
count, including the translated inner WordProgram. The upper bound is on the
executed path, not only the maximum syntactic branch budget.

These are abstract tree-evaluator operations. A dispatch event denotes the fixed
constructor dispatch of that language. Literal interpretation is the existing
word conversion. This trace is not a compiled executable, a hardware instruction
trace, or a proof that code/operand fetches already have addresses in the shared
physical RAM. Its trace lists are proof objects; allocating those lists is not
part of the claimed runtime. The full backend normalization still needs to
implement these control and operand accesses and compose them through all outer
procedures. No assumption of constant-time dictionary operations is introduced.

`WordHashExpressionRegisters` supplies a separate, executable expression compiler.
It emits straight-line literal, external-register-read, arithmetic and RAM-load
instructions. Literal operands in the compiled instructions are already finite
words. The interpreter tail-iterates a read-only instruction list and writes a
finite private register bank `Fin (slots+1) -> Word width`. It has no runtime
expression recursion, operand list or unbounded private-register function.
The external flat Store is a shared read-only parameter during one expression;
there is no copy of its data RAM. A RAM-load instruction reads that Store's heap.

The compiler evaluates the left operand at `base`, keeps its result there and
evaluates the right operand at `base+1`. Its depth recurrence is therefore
`max(depth(left), 1+depth(right))`; a load reuses its address register. The main
correctness theorem holds for arbitrary initial private-register contents and
also preserves all registers below `base`. The independent `compile_fits` theorem
proves every source and destination index is inside the allocated finite bank.
Consequently the interpreter's modulo index conversion does not hide an
out-of-bounds access or unwanted alias on a compiled admitted program.

The public evaluator uses `depth(expr)+1` private words. Compilation correctness
allows their reuse without zeroing them first; the public example chooses zeros.
The public `evaluate` wrapper calls `compile` in its definition. The proved work
equalities and event bounds concern execution of the resulting instruction list;
they do not include constructing that list or running this wrapper end to end.
Precompiling and owning the actual finite program catalog is still required.
Depth and compiled instruction-list length are at most the old expression-work
measure. A subtract instruction retains that measure's two-unit charge; literal,
read, add, multiply and load have one-unit body charges. The sum over the compiled
instruction list equals the original expression-work measure exactly. An explicit
instruction-event expansion is bounded by twelve times that measure. This is
still the stated abstract word-operation model, not CPython latency or a claim
about Lean's host representation of function updates.

Open obligations remain explicit:

- Place the compiled code, list links/operands, instruction pointer and private
  registers in a concrete, simultaneously owned representation, including address
  and literal-field width checks. A finite list parameter is not that proof.
- Replace or parameterize the tree evaluators in the actual outer pipeline and
  prove the initialized update's correctness and primitive-cost composition.
  The current compiler is proved equivalent beside that pipeline.
- Count and place outer frontend/control state, all overlapping bank/caller/unlink
  and expression storage, and prove reachable-state simultaneous total RAM.
- Instantiate graph/certificate/original-label/allocator traces and raw-world
  independence; add standalone query, prefix/per-update and full suffix expectation.
- Complete ordinary BFS/manuscript reconciliation, global registration, a fresh
  whole-project source build/kernel/CI, public artifact pin and final referee review.

The component audit rebuilds current component sources and replays the combined
kernel with pinned cached dependencies. It is not a fresh whole-project source
build, an independent kernel implementation, or verification of either whole paper.
