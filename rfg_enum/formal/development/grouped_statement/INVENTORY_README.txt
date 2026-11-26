SHARED INTEGER-PARTITION ALGEBRA (2026-11-04)
==========================================

Status
------
inventory/InventoryChallenge.lean is a 750-line, 38,304-byte independent
development fragment. Its 30 theorem targets and ten fully field-constrained
representation constructors pass the unchanged official core Comparator,
NanoDa and Lean's default kernel. This is NOT the complete whole-paper
interface, the release root, or exact-public-commit Palomar CI.

Mathematical change
-------------------
Finite integer-partition sums and bounded cycle selections are stated using
ordinary mathematical finite sums. One bilinear convolution, coefficient
matching operator and weighted selection operator replace repeated copies
of the same nested enumeration machinery. Exact bridges prove equality to
the previous concrete six-table evaluator and both endpoint evaluators.
All original proof modules, receipts, counting code and numbers are preserved.

The result still includes every six-table recurrence, its unique all-order
solution, the actual fixed-header graph cardinality, rooted/source/strong
Burnside counts, both distinct-endpoint conventions and both loop policies.
The numerator identities prove integrality before factorial division; the
forced two-vertex edge and all endpoint/loop conventions remain explicit.

This is not minification. Recursive partition-vector and digit-vector
enumerators disappear from the mathematical statement because separate
proofs reindex their duplicate-free complete sums onto ordinary finite
populations. The comparable former region/endpoint fragment has 823 lines.

Trust and exactness
-------------------
The Challenge imports only the two pinned Mathlib modules shown at its top.
Its definition bodies have no computational holes. Ten proof-bearing numeric
constructors are compared through exhaustive equations specifying each bound,
multiplicity, coordinate or complete element list. Their remaining fields
are propositions. CONSTRAINED_IMPLEMENTATIONS.json lists all constraints.

The finite-sum notation uses Mathlib's noncomputable finite enumeration;
that notation is not itself claimed to be executable code. AuditInventory
permits this one explicit mathematical abstraction but checks each sum's
domain is an integer partition or bounded numeric cycle selection. It still
follows the weights and rejects graph-cardinality or other choice oracles.
The proof-side concrete listing/evaluator bridges establish the same values.
No faster algorithm, polynomial unlabeled runtime, or CPython proof is claimed.

Source extraction uses kernel dependencies and retains literal proof-field
references that proof irrelevance may share during elaboration. A diagnosed
Lean matcher-cache collision is isolated for cycleRank and Factorial, as in
the earlier fragments: the checker, kernel and mathematical equations are
unchanged. KERNEL_REPLAY.txt retains the actual three acceptance messages.

Reproduction
------------
Using the repository's guarded local Python runner, from the formal project:

python development/grouped_statement/build_inventory_fragment.py --formal .
python development/grouped_statement/validate_inventory_receipts.py --formal .
python development/grouped_statement/test_inventory_receipts.py --formal .

The bridge/compiler and exact-comparison drivers run serially on .78 under
MemoryMax=7500M, MemorySwapMax=0, TasksMax=64 and bounded runtimes. Only current
reports/diagnostics were retrieved; no proof exports, source checkpoints or
build caches were copied back. Twelve negative receipt controls cover stale
source, failed comparison, missing field constraints, extra axioms, omitted
outputs, missing kernels, oracle/domain errors and whole-paper/runtime claims.

Remaining step 2
----------------
This replaces repeated machinery within the region/endpoint interface. It
does not finish intermediate owner/population meanings, equivariant source
elections, the all-valid cycle-index and derangement producer, inverse
forests/determinants, or refined marked/focus/tower/layered algorithms.
It is also not combined with the labeled/structural/weighted fragment under
one 1,000-line Challenge. All principal claims still have to fit and pass
the exact combined comparison. Step 2 remains OPEN; no release promotion,
push, workflow dispatch, submission or registration was performed.
