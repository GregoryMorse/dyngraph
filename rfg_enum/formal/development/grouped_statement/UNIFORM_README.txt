Uniform labeled arithmetic interface -- verified partial candidate
================================================================

Scope
-----
uniform/UniformChallenge.lean is a 995-line, 58,870-byte independent
mathematical statement. It imports only canonical Mathlib/core. Exact
Comparator, Lean's default kernel and bundled NanoDa accept its Solution.
The computational-hole audit also passes. Only propext, Classical.choice
and Quot.sound are permitted. This is NOT the completed whole-paper
Challenge and has not replaced the release-control pair.

The original 74/74 proof obligations and the earlier 419-line and 839-line
verified fragments are preserved unchanged. Thirteen theorem packages do
not mean thirteen complete principal families.

New mathematical content
------------------------
The simultaneous labeled B,D,A,G,H equations are expressed once as literal
integer arithmetic programs. Each constructor has a displayed finite
expression; every prefix sum expands into binary additions. The table's
finite domain, mass/stage/index schedule, initial zero state, reads, stores
and sequential execution are explicit. The AST has only integer literals,
table reads, addition, subtraction and multiplication: no graph-count oracle
or arbitrary algorithm parameter occurs in the evaluator.

ProgramSpecification proves that this same evaluator produces the actual
strong-rooted, source-rooted and unrestricted-rooted graph counts, with:

  arithmetic operations <= 100 (N+1)^7;
  every intermediate signed integer using <= 60 (N+1)^2 + 2 bits;
  that bit bound <= 62 (N+1)^2;
  uniform word-cost charge <= 225280 growth N^7 M(N^2),

under the explicitly stated monotonicity/linear-domination/constant-scaling
assumptions on the multiplication cost M. These are arithmetic/bit-model
bounds, not a benchmark of Lean's functional reference interpreter or a
claim that list sorting and table lookup take no wall-clock time.

The source/sink and pointed-exit recurrences use programmedReach from this
same evaluator. There is no independently selectable A-table witness that
could disconnect endpoint counts from the main program.

Semantic replacement, not omission
----------------------------------
build_uniform_fragment.py starts with the exact verified 839-line expanded
statement, removes only its scalar LabeledSpecification, inserts the
explicit arithmetic syntax/program, and replaces labeled_package with
executable_labeled_package. The other theorem targets and all seven
fully constrained representation definitions are retained unchanged.

ProgramPackages.program_expression_eq checks every cell constructor against
the already proved native arithmetic expression. program_cells_eq,
program_run_eq and program_cache_eq connect the complete domain/schedule
and interpreter to that proven algorithm. program_operand_values_eq and
program_intermediates_eq identify all actual intermediate integer values.
programmed_reach_eq connects the common endpoint table to the native
RegionReachablePoolAssemblyNumber. These bridges, not a numerical spot
check, justify replacing the duplicate scalar recurrence description.

Evidence and reproduction
-------------------------
uniform/BUILD_REPORT.json binds the Challenge bytes, baseline and all four
new generator/model inputs. PROGRAM_VERIFICATION.json binds both new proof
modules. COMPARISON.json binds the independent Challenge, Solution and
Comparator configuration, records five successful commands and the pinned
unmodified Comparator source hash. KERNEL_REPLAY.txt records both kernels.
DATA_HOLE_AUDIT.json and DATA_AUDIT_VERIFICATION.json bind the independent
computational-hole scan. Proof exports and build caches are not included.

From this directory, with the repository's normal guarded Python runner:

  python build_uniform_fragment.py --baseline .
  python validate_uniform_receipts.py
  python test_uniform_receipts.py

The rejection test checks eight stale/failing/overclaiming mutations. A
rebuild must reproduce identical bytes before the retained receipts apply.
verify_uniform.py and run_uniform_data_audit.py document the capped Linux
verification commands in the isolated .78 workspace. A clean official
whole-repository preflight at the final public commit is still required;
standalone acceptance does not substitute for it.

Remaining work and the statement-size constraint
-----------------------------------------------
The five remaining groups are:

1. Equivariant region/profile recurrences, orbit transfer and rooted Burnside.
2. Equivariant two-colour source-component election assembly.
3. All-valid finite-state cycle-index counting and derangement evaluation.
4. Equivariant inverse forests/determinants and unlabeled some-elections.
5. Refined marked/focus/tower/layered finite evaluation algorithms, including
   the optimized grouped inverse-mass kernel not supplied by its ungrouped
   mass recurrence alone.

Recognition alone does not settle group 3; a generic computability statement
does not settle groups 1--5. The manuscript's illustrative eleven-state
compression is conditional; it must not silently become an unconditional
minimal-state claim in the publication interface.

With only five physical lines left in this candidate, the next task is a
more compact mathematical formulation with a claim-by-claim equivalence
audit. Appending interfaces, minifying syntax, hiding algorithms, weakening
claims, or treating package count as family closure cannot finish step 2.
No impossibility of a faithful single-entry formulation has been proved.
No paper or registry split, external push, CI dispatch or submission has
been performed or authorized by these verification receipts.
