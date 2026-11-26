# Graph and head phase model

This is a necessary D2 / S04.expectation component for `LEX:thm:complexity`,
`LEX:complexity:probability` and `LEX:lem:aux`. Acceptance requires a fresh
`HEAD_MEAN_ACCEPTED.json`; a draft or compiler progress proves no exit.

The mathematical procedure uses the existing dictionary request semantics,
stored circular adjacency, tree edits and indexed predecessor scan. It adds
no dictionary implementation. The concrete supporting realization is reused
solely to discharge the selected standard dictionary probability/cost law.
Logical lists, cursors in proofs and source-reference trees are proof data.

`test` executes raw-parent/root-index queries and two position queries. Its
Boolean result is exactly the maintained source predicate. Reading the
default parent's position even when it is unused is bounded extra work and
is explicitly charged. Dictionary replies determine the executed branch.
`run` retains the source insertion/deletion/unchanged cases. The deletion
branch executes its stored incoming row, removes the selected edge, then
executes the prefix predecessor scan. The alternative attachment/level
branch is present in the procedure, but the old maintained first-parent
invariant derives its absence on the valid old state and edited graph.

`correct_mean` derives the represented exact `PaperHeadStored.run` tree and
preserves the logical position/incoming maps. Its old table family is at
head entry; it is not an assumed final representation. `edit_correct_mean`
goes earlier: from the OLD represented graph it executes both adjacency
edits and passes the RETURNED incoming native layout/table into `run`.
Edited row representations and the corrected head-tree family are outputs.
All branches use the same retained affine seed. Finite-sum linearity and
the proved seed-independent logical replies/cursors justify the expectation;
no fresh-seed or conditional-constant-cost premise is introduced.

The head phase mean is bounded by `268435456*(indegree_new(y)+1)` units; the
graph edit plus head mean is bounded by `1073741824*(indegree_new(y)+1)`.
These loose constants include actual dictionary execution, row traversal,
test reads, scan and tree edits. Record growth is at most 32 per tree bank.
They are model operation bounds, not Python latency or host allocation claims.

Old label, position-value, level-increment, handle-frontier and record-room
domains remain explicit. Global instantiation is D4. Rank/certificate,
position and later cleanup/boundary/cache costs still need composition on
the same execution, followed by initialized per-update/history expectations.
The accepted suffix/source-entry results must be reused. No new per-field
backend realization is a completion gate. Whole-paper verification remains
open, with the existing 17 major obligations unchanged.

Acceptance `headmean_04` checks 532 modules / 2,850 public theorem
declarations, including seven new results, with fresh original-module
type/axiom/kernel replay under Lean 4.35.0-rc3. Four bounded submissions
preserve all first-submission theorem and algorithm-definition text exactly.
Proof-only repairs resolve implicit width parameters and aliases, and use
small cost identities instead of evaluating whole dictionary procedures.
The file-local elaboration depth is bounded at 2,048; original theorem
heartbeat allowances and all memory/process safeguards remain enforced.
