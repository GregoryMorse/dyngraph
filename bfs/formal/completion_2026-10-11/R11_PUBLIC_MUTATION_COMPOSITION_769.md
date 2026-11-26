# Original state-only overwrite and insertion: checked at 769

Six public modules and 17 new named statements passed Lean 4.35.0-rc3. The
independent validator reconciled the exact returned sources, pinned dependency
objects, literal statement types, allowed axioms, frozen runtime definitions
and original theorem headers. The current development contains 579 named
statements in 109 named modules, with an 864-module dependency closure.
This is a component source/type/axiom result. Fresh whole-source/imported-kernel
acceptance and whole-paper verification remain incomplete.

| Module | Statements | Result |
| --- | ---: | --- |
| CPUCoreList | 4 | The original supported stack-list compiler, state-only execution, full-bank/CoreRep/Cache preservation and at most 448 operations per source instruction. |
| CPUCoreCallback | 6 | Actual native callback execution, derived readiness and full-bank/CoreRep/Cache continuation, at most native allowance plus 55 operations, and kernel/caller physical specification identities. |
| CPUCorePipeline | 1 | Composition of the original list compiler and callback, with their summed measured charge. |
| CPUSequence | 1 | Generic correctness/cost composition; concrete continuation obligations are discharged in the component. |
| CPUQueryPipeline | 1 | Checked query followed by the list/callback continuation, with both reference result and summed charge. |
| CPUBankMutation | 4 | Original overwrite and insertion correctness/cost results, plus their stored-core consequences. |

Overwrite executes the original query, `overwriteInputsCode` and overwrite
callback. Its result is exactly `PhysicalKernels.overwrite`, with charge at most

`query charge bound + 448*overwriteInputsCode.length + (native allowance+55)`.

Insertion executes caller restore, `putInputsCode`, insert and flag callbacks.
Its reference is the exact physical expression in the original
`BankMutation.insert_refines`, with charge at most

`3*(native allowance+55) + 448*putInputsCode.length`.

Both retain an explicit full-bank/CoreRep/Cache witness and derive stored-core
results. Initial representations and the original width/supported-code
premises are retained; all intermediate safety and readiness facts follow from
the checked procedures. The five computational runtime definitions are pinned
in [R11_mutation_progress_769.json](R11_mutation_progress_769.json). Their bodies
contain no execute/profile/charge/event-writer calls. Runtime source/AST
construction and allocation remain outside these literal execution counts.

Attempts 763–768 and their exact failure evidence remain archived. Attempt 768
closed the query/continuation proof; 769 closed overwrite. The successful repair
remembers computed intermediate states with explicit equalities, avoiding deep
kernel expansion during composition. It changes proof bodies only. Runtime
definitions, original theorem headers, operation targets, linter and resource
limits were preserved. No Python, manuscript, benchmark or table source changed.

The six-attempt 764–769 card added 17 checked statements and closed zero full
deliverables. [R11_public_card_review_764_769.json](R11_public_card_review_764_769.json)
records every terminal run and archive hash. The next 770–775 card covers the
original pair guards, put branches and save/query prefix. Required enclosing
frame/input/metadata observations, whole Core/Step/initialized History,
finite stored controller/code/source construction, allocation/lifetimes,
simultaneous RAM, graph expected time, ordinary BFS, both manuscripts and final
source/kernel/CI/public-artifact/referee/Palomar gates remain open.

No final accepted proof credit is added; overlapping component and registered
inventories must not be summed. The full goal remains active. No remote job
remains from these runs.
