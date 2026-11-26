# Compacting erase selected operation model

This component extends the immutable `R11_BANK_COST_MODEL.md`,
`R11_MUTATION_COST_MODEL.md`, `R11_UNLINK_REFERENCE_MODEL.md`,
`R11_LOOP_COST_MODEL.md` and `R11_STACK_PHASE_MODEL.md` conventions.
It does not change any predecessor runtime definition or the Python implementation.

`WordHashPhysicalEraseCallCost` observes the actual callback refresh and enclosing
unlink/plant/close procedures. Runtime arguments contain returned head/live words,
the saved payload and the current shared-RAM state. They contain no supplied
output bank, heap snapshot, return stack or cost oracle. `callbackFactor` absorbs
the refresh's existing fixed frontend allowance, the bank reference multiplier
and four selected callback units.

The protected callback runs the existing four-word save/resave code through the
finite-word stack worker, invokes actual unlink and then runs the actual pop code.
Both stack code bounds are discharged from their literal instruction lists and
the existing `512 * instruction/list bound` theorem. Eight additional selected
wrapper units cover this composition. `protectedFactor` absorbs those terms.
The original shared-RAM representation, bank layout, heap separation and actual
stack-capacity conditions are used; they are not replaced by cost contracts.

The two found branches use the actual returned counters. The relocation branch
resaves the popped payload, performs its second protected unlink, plants the
saved record at its saved address and closes the bank. The last-slot branch
closes after its first protected unlink. Reference costs are coupled through
the same intermediate representations used by the existing correctness proof.
The existing live-count and saved-word preservation theorems discharge admission
to the second unlink. Branch composition adds two or seven selected units.

`WordHashPhysicalEraseCost` adds the actual original-key copy and query, cursor
calculation, tail WordProgram, both missing cases, branch selection and hashed
entry. The search copy allowance is computed from the literal original-key code.
The tail allowance is `512 * instructionBound (wordCode tailCode) + 16`, so it
counts the existing executed WordProgram through the proved stack-phase charge.
It is a fixed syntactic bound, not an assumed constant-time dictionary call.

Inside erase the missing test and returned-outcome extraction have 64 selected
units, the load-missing test path another 32, and successful branch selection
and outcome extraction another 64, in addition to the literal test/expression
work and all executed child charges. The `branchOverhead` of 256 plus both test
works and the last-slot expression work dominates these fixed terms. Hashed
entry uses the previous counted ingress/ABI/hash body, plus four selected units.
The two outcome counters are read from the actual current or returned state.

Erasure identifies each observer's state or outcome exactly with the corresponding
actual procedure, without changing its execution. The full erase theorem combines
state representation, returned head/live equality, separated heap equality and
cost over the same admitted inputs. A final bridge multiplies the existing logical
erase-to-ABI-work bound by the physical erase factor.

These units are selected WordRAM/body/stack/test/expression counts with explicit
wrapper allowances. They are not Python latency, CPython allocation/GC costs, or
the completed normalization to every primitive in the manuscript. The observers
are proof-only and introduce no counters into the runtime implementation.

This closes the local compacting erase composition. Migration/controller/Core,
producer/preparation/Step/initialized History total costs and seeded expectation
still need composition. Read-only program/operand/list ownership, outer-control
placement, simultaneous total RAM, graph/original-label/allocator/suffix coupling,
Python refinement, whole-paper runtime and final submission gates remain open.
The audit rebuilds the current component source modules and performs fresh combined
kernel replay including pinned cached dependencies; it is not a fresh whole-project
source rebuild or an independent kernel implementation.
