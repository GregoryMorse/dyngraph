# Exact operand pair and full shift caller: 731

Fifteen additional statements passed under Lean 4.35.0-rc3. Three modules were
compiled afresh; 73 exact source/object pairs from 727 were reused. All 436
statement types and their allowed axioms were checked again. This is an
incremental development check, not a fresh whole-source or imported-kernel audit.

| Component | Statements | Established result |
| --- | ---: | --- |
| CPUStoredCore | 2 | Actual stored core observations follow from the full bank representation; the existing bank constructor instantiates them. |
| CPUOperandPair | 9 | The original pair preparation and operand loads run through the existing compiler. Initial representation and Cache derive intermediate safety, operand values, reference state and Cache; execution costs at most 112 selected operations. |
| CPUShiftCaller | 4 | The same original shift-register procedure composes operand preparation, both checked shift suffixes and register write-back. Execution costs at most 157; the actual 85 bank writes plus execution cost at most 242. |

Initial abstract representation and logical Cache remain premises. There is no
future safety, operand or cost premise in the full caller theorem. Direction is
a prepared code-family parameter. Source/AST construction, enclosing stored
code and dispatch ownership, allocation and lifetimes are outside these literal
counts. These are selected operation counts, not Python latency or total RAM.

Attempts 728–730 are archived with exact inputs and failed logs. The passing
repairs change only proof normalization: the layout width, a direction-specific
count and a let-bound initial state. Runtime definitions, theorem headers,
targets, strict linting and resource limits are unchanged.

The next specialized hash candidate has 16 statements in two new modules.
Attempt 732 stopped at the module import boundary before checking those proofs:
Lean rejects a new `module` importing the existing legacy dependency chain.
Both new files retain the required headers and public interfaces. A separate,
freshly checked dependency migration is required; old receipts cannot certify
the changed source bytes. No hash bound or migration success is claimed.

The active 728–733 card has gained 15 development statements and closed none of
its six full deliverables. Controller composition, finite code/source ownership,
construction and allocation, total simultaneous RAM, same Core/Step/initialized
History composition, graph expected time, ordinary BFS, manuscripts and the
final fresh source/kernel/CI/public artifact/referee/Palomar gates remain open.
Accepted backend 641/3383 and registered inventory 7370/2316 are unchanged and
are not additive with the 436 development statements. No shipped Python,
manuscript, benchmark or table source changed.
