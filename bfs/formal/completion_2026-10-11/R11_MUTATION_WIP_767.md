# Mutation proof checkpoint, 2026-11-04

Historical checkpoint: the failed composition below was subsequently repaired
and checked at [attempt 769](R11_PUBLIC_MUTATION_COMPOSITION_769.md). Its exact
failed inputs and evidence remain preserved.

This is unfinished work. The current passing source snapshot remains attempt
762: 562 named statements in 103 named modules, with an 858-module dependency
closure. No new passing component or accepted proof credit is added here.
The whole-paper verification goal remains active and incomplete.

| Attempt | Modules compiled before failure | Failure |
| --- | --- | --- |
| 763 | CoreList, CoreCallback | `CPUBankMutation.overwrite_correct_cost`: kernel recursion |
| 764 | CoreList, CoreCallback, CorePipeline | `CPUBankMutation.overwrite_correct_cost`: kernel recursion |
| 765 | CoreList, CoreCallback, CorePipeline | `CPUQueryPipeline.correct_cost`: kernel recursion |
| 766 | CoreList, CoreCallback, CorePipeline, CPUSequence | `CPUQueryPipeline.correct_cost`: kernel recursion |
| 767 | CoreList, CoreCallback, CorePipeline, CPUSequence | `CPUQueryPipeline.correct_cost`: kernel recursion |

All five jobs are terminal. Their exact inputs, returned sources, compiler logs,
terminal observations and hash-checked result archives are retained in
`R11_public_component_763` through `R11_public_component_767`. The machine-readable
inventory is [R11_mutation_wip_767.json](R11_mutation_wip_767.json).
These are failed component runs; successful individual compilations have not
been credited as a complete source/type/allowed-axiom audit.

The six draft modules contain 17 proposed statements. Four modules compile in
the last incomplete run. The query/continuation composition fails; the dependent
mutation module is skipped. Preserve the draft and evidence rather than deleting
proof work. The draft manifest records these different states explicitly.

The next available attempt is 768, within the existing 764–769 card. Generalizing
the computed query state with an explicit equality is a proposed repair, not a
verified result. Preserve the original runtime definitions, theorem headers,
charge targets and resource limits. Then complete the original overwrite/insert
composition and the remaining put/controller/RAM obligations in the active card.
All six full deliverables remain open.

No Python, manuscript, benchmark or table source changed. No verification job
was launched for this housekeeping checkpoint. The Lean version remains
`leanprover/lean4:v4.35.0-rc3`; no limits were raised.
