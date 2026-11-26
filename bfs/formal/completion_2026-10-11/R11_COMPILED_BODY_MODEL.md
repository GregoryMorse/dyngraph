# Compiled ABI, word and caller bodies with a reusable finite scratch bank

This extends the immutable primitive/expression substep. It closes the P03 body
compilation substep when the accompanying receipt passes. It does not close the
enclosing primitive-normalization and simultaneous-RAM card. The predecessor
runtime definitions, Python implementation and measured performance tables are
unchanged.

`WordHashCompiledBody.Program` contains skip, assignment, store, sequence and
branch nodes. Expression bodies are already compiled straight-line instruction
lists with finite-word literal operands. The runtime expression interpreter
does not construct an expression AST or operand stack. The target state contains
the original flat Store and one finite private scratch bank. Every sequence and
selected branch receives the actual returned store and scratch bank. A branch
also receives the scratch state returned by its comparison preparation.

Assignments evaluate into scratch register 0 and write the selected external
register. Stores and comparisons evaluate their left operand at register 0 and
their right operand at register 1. The expression compiler's lower-register
preservation theorem keeps the left result available. A store writes the actual
incoming data heap at that computed address. No second data-memory heap, supplied
output store, cost contract, or prospective admission trace is introduced.

ABI scratch need is computed from the actual source syntax: assignment uses the
expression depth, store/test pairs use `max(depth(left), 1+depth(right))`, and
sequences/branches use the maximum of all relevant needs. This is bounded by the
existing syntactic ABI-work bound. The correctness theorem accepts arbitrary
initial scratch contents and any finite scratch bank satisfying this computed
bound. All source and destination indices of every compiled instruction, including
unselected branches, are separately proved to fit that bank. The scratch bank is
reused; a new bank is not allocated for each expression or recursive call.

`WordHashCompiledCaller` compiles all caller locations, not only the current ABI
frame/packet subset. A single bank of two private words suffices for an arbitrary
caller body. Its expression and pair proofs cover the actual literal/register
instructions, and its branches use the same target Program and scratch state.

`WordHashCompiledCatalog` instantiates these bounds instead of leaving the
scratch capacity as an input contract. Arbitrary ABI bodies have a canonical
bank of `need(code)+1` words, and arbitrary caller bodies use two words. Every
entry in the actual complete 27-kernel inventory uses the same fixed bank of
`1 + max(2, maximum computed kernel need)` words. Membership and admission follow
from that inventory's completeness theorem. This constant depends only on the
fixed programs, not width, graph size, key values, history or a supplied trace.
Its need is also bounded by the existing fixed kernel-program budget. This is
scratch instantiation; it is not ownership or placement of the program catalog.

For both compilers, the complete resulting Store equals the corresponding old
flat evaluator's Store, including its heap. A second observer sums compiled
expression instruction work, assignment/store writes, comparison and selected
branch/sequence costs. That count equals the old executed `charged` count exactly;
the equality follows the actual intermediate states and selected branches.
It is not merely a maximum-branch bound. The word-program endpoint composes the
ABI compiler with the existing WordProgram translation.

The expanded profile uses the previous expression instruction-event trace and
fixed outer allowances: skip 4; assignment expression events plus 8; store events
plus 12; sequence child profiles plus 4; branch pair-expression events plus the
selected child profile plus 12. Its whole Store erasure is proved, and its charge
is at most 16 times the old executed body count. These remain stated abstract
event/wrapper units. A fixed allowance is not yet a proof that the full outer
control and operand access have been placed in a literal word-RAM instruction
machine. That further normalization is still P04/P05/P06.

The target Program is compiled before its interpreter runs. The bounds are for
executing the compiled Program, excluding constructing its expression lists and
control tree. Concrete program/list/operand storage, instruction pointer and outer
continuation placement are not proved here. Nor does this component substitute
the compiled bodies through the current physical Core/Step/initialized History.
The old pipeline remains unchanged and the new compilers are equivalent beside it.
Its existing selected-cost and fixed-edit uniform-product average are preserved.

Remaining obligations include actual finite-catalog preparation/ownership and
width guards, fixed outer control representation, compiled-body substitution and
complete primitive composition through initialized History, and simultaneous
program/control/bank/caller/unlink/expression RAM on reachable states. Graph,
certificate, original-label, allocator, query and raw-world coupling, per-prefix
and per-update expectation, whole suffix time, ordinary BFS/manuscripts, global
registration/fresh whole-source kernel/CI and public artifact/referee/submission
remain open. Neither whole paper nor Python runtime is verified by this receipt.

The audit rebuilds current component sources, checks literal theorem types and
allowed transitive axioms, and runs a fresh combined kernel replay including
pinned cached dependencies. It is not a fresh whole-project source rebuild or an
independent implementation of Lean's kernel.
