# Closed pointer procedures and their cost interpretation

This component supplies a necessary dependency of `LEX:extra:child_index` and
`LEX:thm:complexity`, under `S01.model` and `S03.maintenance`. The exact proof
targets and exits are in [POINTER_CARD.json](POINTER_CARD.json).

The existing `CircularProgram` uses mathematical continuations. A generic
continuation could compute something expensive between field operations, so its
selected field counter alone is not a general RAM-time theorem. The new code is
first-order and fixed: `clear`, `append` and `erase` contain no user callback or
data-dependent code constructor. The input handle is data supplied to the same
code, not a newly constructed program. Row lists occur only in specifications.

## Explicit computational model

The model is pointer/record RAM with atomic handles, fixed-field random access,
bounded-word scalar values and ordinary control. An optional pointer is a tag
and one pointer word. `Handle capacity = Fin (capacity+1)` supplies a bounded
identifier universe without modulo truncation. Interpreting it in a word RAM
requires word width sufficient for the finite record/address universe, static
code and scalar values. Establishing that convention for the whole graph
maintainer remains a separate `S01.model` dependency; an arbitrary host
implementation of `DecidableEq` is not being assigned constant running time.

Functional heap maps describe memory contents before and after in-place
operations. They are not chains of host closures being evaluated in constant
time, and putting an existing heap into a `Frame` does not copy all its cells.

`Address` and `Value` are finite expressions with no arbitrary function calls.
Address defaults are charged even when their values are not selected. The
word-operation budgets are explicit:

| Model construct | Budget |
| --- | --- |
| Input handle | 1 word move |
| Cached optional pointer | 2 word moves |
| Null optional pointer | 2 constant writes |
| Construct a pointer value | address budget + 2 |
| Cached pointer with default address | default budget + 4 |
| Field read to a local | address budget + 6 |
| Field write | address budget + value budget + 4 |
| Head read / head write | 4 / value budget + 2 |
| Instruction advance / return | 1 / 1 |
| Tag branch | 3 plus the chosen continuation |
| Optional-pointer equality branch | both value budgets + 5 plus the chosen continuation |

These are conservative word-operation allowances for fixed-field addressing,
loads/copies, assignments, tests and control. They define the costed mathematical
semantics, not processor cycle timings. There is no hypothesis that an entire
procedure costs a constant or that its input already satisfies a desired bound.

`Executes` gives costed big-step rules independently of `Code.run`. The proof
must construct an execution for every input and show every execution agrees
with the evaluator. The finite syntax derives termination without fuel or a
termination contract. `Code.budget` uses syntactic sequencing and branch maxima;
the budget theorem is proved by induction on the code.

## Closed calls and state correspondence

Call setup pays eight additional word operations: initialize three cached
optional pointers (six words), bind the input handle and enter control. The
proved complete call allowances are 25, 75 and 109 word operations for clear,
append and erase respectively. This includes empty, singleton, head-removal and
other-node branches, including scalar tests and cleared links.

The refinement theorems include both store contents and the old selected field
count. Thus replacing these operations preserves their existing graph-client
results and selected accounting. The extra word budget belongs to these same
operations; no correctness theorem about a different procedure is substituted.
Represented-list preservation is transferred from the existing append/remove
theorems after exact store equality is established.

`Code.touched` is a logical footprint observer, not a list the procedure builds.
The frame theorem shows that next/previous fields outside that footprint
are unchanged. Its length is bounded by the field count. Costs, field counts
and footprints are mathematical observations, not extra lists or counters
allocated by the pointer procedure. These facts justify local mutation; they
do not prove a bound on all allocated graph storage.

## What remains outside this component

Dictionary membership/handle lookup, fresh-handle allocation and reuse,
whole-maintainer address bounds, other graph operations, expected hashing time
and covered simultaneous workspace still need their own arguments. The pointer
heap's finite address capacity is not assumed proportional to the live graph.
The three cached optional pointers account for six persistent scratch words;
this observation is not a theorem about all temporary/code/allocator space.

No Python, host interpreter, ABI, compiler output or concrete allocation system
is a target. The [accepted fresh receipt](evidence/pointers_05/result.json)
checks all 291 source modules, 1,478 theorem statements, allowed axioms and the
imported kernel closure, including both generated audit roots. Its exact
source/ZIP reconciliation is in [current_evidence.json](current_evidence.json).
This component does not close the entire paper's complexity theorem.
