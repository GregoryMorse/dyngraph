# Actual tree queries, level changes and preparation

This packet supplies necessary D1/S03/S04 dependencies of
`LEX:thm:complexity`, `LEX:lem:correction`, `LEX:extra:child_index` and
`LEX:complexity:probability`. [The card](TREE_PREPARE_CARD.md) fixes its target.
Full reparent/assign/cleanup and the later algorithm/history/space joins remain.

## Replies drive the actual procedure

`PaperTreeReadWord.inspect` reads the raw parent from the scalar dictionary
and real-root membership from the root dictionary. Both are actual word
requests; their replies determine the result and their complete executions
are charged. It preserves logical records and derives the common post cursors
and all physical dictionary models. `parent` decodes those actual replies and
returns precisely `PaperTreeEdits.parent`'s result.

Inspection eagerly reads both guard fields, including in the absent-parent
case. This adds a charged constant query to that branch. It assumes neither
the branch nor the reply. It does not scan a source map, tree or parent list.

`PaperTreePrepareWord.prepare` dispatches on these replies to the accepted
full node creation, full edge detachment, or unchanged native state. Its
correctness/mean theorem joins the SAME execution's complete source state,
post representations, physical dictionary models and common cursors, native
RAM, bounded fields and original `VirtualPrepare.Prepared` invariant.
The missing-node and real-parent preconditions are derived from the OLD
source tree model and the replies, not supplied as desired next invariants.

The three tables and native RAM are the existing computational model. Source
trees, row lists and logical records are proof views, not runtime arguments.
Returned functional states describe memory updates; they copy no table or heap.
Scalar tag-8 entries remain separate from grouping's tag-8 scratch table.

## Coupled level operations

`levelClient` reads a parent's level and writes the incremented level to the
target on the resulting SAME scalar dictionary. `level_meaning` derives exact
source scalar state, bounded post-fields and the full 128-word/two-request
meter. `level_correct_mean` joins the full represented tree/native state,
physical models/common cursors, source semantic validity, record growth and
full retained-seed mean. Genuine source conditions require a present non-root
target; increment room is an explicit local word domain.

For node preparation's root increment, `root_level_room` instead derives room
from the old related tree's actual root level zero. It is no extra caller
increment contract. The subsequent generic parent-level increment still needs
its own globally derived bound in the full algorithm.

## Derived growth and complete means

`run_growth` combines single-client correctness with `client_growth` and the
old physical dictionary invariant. `node_growth` and `edge_growth` instantiate
it using the actual proven request budgets; framed tables keep their size.
Preparation derives a uniform growth bound of 12 records per table. Its two
guard reads change no records. No next record size or desired cost is assumed.
`Room`/`room_after` express only finite-word capacity; concrete callers supply
their already derived growth result.

Source frontier bounds are independently derived: preparation increases the
child frontier by at most two and the root frontier by at most one. They are
identifier-growth facts, not counts of allocated live records or peak space.

| Actual procedure | Full retained-seed mean bound |
| --- | ---: |
| Raw parent/root-edge inspection | 4,194,304 |
| Decoded parent query | 8,388,608 |
| Coupled level read/write and state wrapper | 4,194,304 |
| Full preparation, all three branches | 33,554,432 |

Lean's finite-sum notation multiplies these constants by
`PaperAffineHash.samples width`. They include every actual dictionary execution,
native node/edge work and fixed wrapper/control operations, not just request
tokens. They are conservative operation bounds, not latency measurements.
Logical records/cursors and source input are common to the seed family;
physical layouts may depend on their retained seed and earlier operations.
Tables can share that seed: mean linearity requires no inter-table independence.

## Remaining scope

Old bounded fields, labels, native frontier margins and record room are explicit
local domains. No total cost, scan multiplicity or desired output is a premise.
D4 must derive the remaining domains through histories and prove simultaneous
live/inactive/transient/scratch/migration space and reclamation. Growth bounds
alone do not prove that space theorem.

Use these clients and their prepared invariant/growth/frontier results for
full reparent/assign/cleanup, then lazy first-hit/head/boundary execution.
D2/D3 SAME active/all-entry composition, corrected component accounting,
ordinary BFS S05-S07 and S08 retain their exits. This closes no whole paper
claim and adds no host-runtime, ABI, compiler or concrete allocation gate.
