Closed two-protected-root evaluator -- 2026-11-05
================================================

The numerical R_2 evaluator now has a closed weighted terminal-fan producer
and both protected grouped assemblies. No graph-count or terminal-count
function is supplied as a numerical input. Actual graph populations appear
in the specification as the answers the finite iterations must produce.

The independent statement is 463 physical lines / 19915 bytes, with 33
proposition targets, SHA-256
7100083fd647e05037f892b616d315bf45c3a8a1a0e00e1da0060dc6a1bb851d.
Its seven main fields include the entire four-field closed-fan specification:

  terminal: actual terminal degree structure, all-root reducibility, exact
    (n-2)! * 3^(n-2) count and complete weighted fan predecessor recurrence;
  protectedRootOnly: the retained-root-only kernel, including zero mass;
  fuel: every adequate iterate equals the original weighted two-root count;
  count: the closed numerical output equals that original graph count;
  allLabels: the same answer for every finite carrier and distinct roots;
  nonnegative: every adequate signed iterate is nonnegative;
  secondMoment: unit masses give the actual R_2(n), for every n >= 2.

Fan queries decrease physical carrier size. Quotient queries decrease the
ordinary-word length. Both start from zero, with sufficient fuel made
explicit. Complete product-binomial multiplicities, selected/remainder words,
both protected root blocks, predecessor sums and exterior endpoints remain.
See closed_two_header/SEMANTIC_CROSSWALK.txt for the exact original graph
families, zero/repeated mass conventions and public Python correspondence.

Evidence
--------
All five authored source/audit modules compile serially under Lean 4.35.0-rc3
on .78 in enum-two-header-source-20261105-03. The statement/proof-axiom audit
passes, using only propext, Classical.choice and Quot.sound. Its refreshed
inspection passes in enum-two-header-inspect-20261105-01.

The unchanged official Comparator, Lean default kernel and pinned NanoDa
pass in enum-two-header-exact-20261105-02. The actual independent data audit
checks all 93 computational definitions and finds no computational holes.
Peak exact verification memory is 680509440 bytes; swap limit is zero.
Exact source binding and all fifteen corrupted-receipt controls pass. Only
the current reports were retrieved, not exports, checkpoints or build caches.

Statement emitter repair
------------------------
The first exact comparison correctly rejected an inherited-instance mismatch.
The source type of finiteFanBlocks is

  forall {V : Type u} [Finite V] (a b : V), Finite (AnchoredBlock V a b).

Replacing its proof with a hole had caused Lean to drop [Finite V] from the
generated statement, making that statement different and stronger. The
versioned build_program_interface_v2.py explicitly preserves this inherited
parameter on instance headers. The same repair applies to finiteTwoRootGraphs
and finiteTerminalGraphs. Eight local regression tests cover preservation,
idempotence, named binders, multiple carriers and malformed input. The exact
Comparator, not the text repair, establishes final type correspondence.
Legacy builders and all earlier verified payload bytes remain unchanged.
Temporary type-diagnostic Lean files were removed after recording this result;
the passing exact comparison and reports are retained here.

Reproduce payload generation from the repository root:

  python rfg_enum/formal/development/grouped_statement/build_program_interface_v2.py --formal rfg_enum/formal --report rfg_enum/formal/development/grouped_statement/closed_two_header/STATEMENT_DEPENDENCIES.json --output rfg_enum/formal/development/grouped_statement/closed_two_header --challenge ClosedTwoHeaderChallenge --solution ClosedTwoHeaderSolution --proof-module ClosedTwoHeaderSolutionRoot

Scope
-----
This independently exposes lem:two-terminal and thm:t2-two, not a new registry
entry or the entire paper. No new running-time, memo-storage or CPython
interpreter claim follows from the mathematical normalization. Original
Python/OEIS values, the 74 established proofs and paper assets are unchanged.

Remaining source/memo interfaces, unpointed/election producer consolidation,
actual complete at-most-three-entry fit, final clean/public CI and manuscript-
free release artifacts are separate gates. No release root was promoted;
nothing was pushed, dispatched to external CI or submitted.
