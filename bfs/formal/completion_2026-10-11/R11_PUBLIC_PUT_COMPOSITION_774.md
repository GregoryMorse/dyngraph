# Original prepared put core: checked at 774

Four public modules and 16 new named statements passed Lean 4.35.0-rc3.
Independent validation reconciled returned sources, exact cached dependency
objects, all 595 named development statement types and allowed axioms, runtime
definitions and original theorem headers. The development has 113 named
modules and an 868-module dependency closure. This is component source/type/
axiom evidence; fresh whole-source/imported-kernel acceptance remains open.

| Module | Statements | Result |
| --- | ---: | --- |
| CPUPairGuard | 9 | The same `PairGuard.prepare` and operand loads are lowered safely. The actual comparison, full-bank/CoreRep/Cache continuation, derived readiness, state-only erasure, and original missing/room meanings are proved. |
| CPUBranchSequence | 1 | Generic three-way branch composition; every premise is discharged by an actual checked procedure in the concrete put theorem. |
| CPUPutCases | 3 | Original restore/overwrite/finish-true, insert, and finish-false branches; same `PutCases.afterExpected`, selected operation charge, and stored-core result. |
| CPUPutCore | 3 | Caller save, original query, and those branches compose to the same `PhysicalKernels.put`, with full-bank/CoreRep/Cache, summed charge, and stored-core consequence. |

Each pair guard uses at most 14 backend operations, translated to at most 112
CPU-target operations, followed by four comparison-prefix operations and one
comparison: at most **117** measured operations. The put bound is exactly

`CPUPutCore.startBound base reference + CPUPutCases.afterBound base (BankPutCore.searched base reference)`.

It adds the derived callback/query bound to the selected branch, including both
guards where applicable. These counts describe CPU-target primitive execution
measured by the separate profile functions. Lean evaluation, source/AST
construction and allocation are outside the literal counts. The eight
computational declarations pinned in
[R11_put_progress_774.json](R11_put_progress_774.json) contain no execute/profile/
charge/event-writer calls; they use the checked state-only CPU and mutation
evaluators. This inventory is not a host-language runtime or space theorem.

Initial full-bank/CoreRep/Cache and the original `7 < 2^dataWidth` condition
remain explicit. Intermediate load safety, Cache, readiness and comparison
outcomes are derived. The generic branch theorem leaves no desired result,
charge or readiness contract outstanding in the concrete theorem.

Attempts 770–773 retain exact inputs/results and diagnostics. PairGuard compiled
in each; the concrete case theorem hit kernel recursion. Generalizing states
and a local auxiliary proof did not resolve it. Attempt774 factors the branch
logic over abstract state/view/reference types and instantiates it with the
same actual guard/mutation/callback proofs. Runtime definitions, original
theorem headers, charges, linter and limits are unchanged. No Python,
manuscript, benchmark or table source changed.

This closes the **prepared put core**. It does not close the enclosing
`PhysicalBank.put`: incoming-word transfer, setup/hash, payload installation,
bank return, and required incoming/frame/metadata/payload observations must
still be composed. In particular, `CoreRep` alone does not supply the extra
address observation required by payload installation.

Attempt775 remains in the current 770–775 card, for payload lowering and the
prepared bank-return continuation. All six full deliverables remain open:
finite stored controller/code/source construction, allocation/lifetimes and
simultaneous RAM, whole Core/Step/initialized History, graph expectation,
ordinary BFS, both manuscripts, and final source/kernel/CI/public artifact/
referee/Palomar gates. The full goal stays active. No remote job remains.

No final accepted proof credit or whole-paper verification is claimed.
Overlapping component, registered and accepted-backend inventories must not be
added together.
