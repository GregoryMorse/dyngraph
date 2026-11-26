REFINED DAG AND COVERAGE INTERFACE -- VERIFIED COMPONENT
======================================================

refined_dag/RefinedDagChallenge.lean: 230 lines, 9435 bytes. Exact-source
official Comparator, default Lean kernel, pinned NanoDa and a separate
kernel-expression computational-hole audit pass. Source-binding validation
and 15 corrupted-evidence controls pass. Only the three standard permitted
axioms occur. This is NOT whole-paper closure or a clean public CI build.

The arithmetic is literal finite summation and natural binomial choice,
not a graph-count callback. The physical interpretation is Nat.card of
explicit finite graph populations. DagCoveragePackages and RefinedDagBridges
prove equality to the established native recurrences at every order.

Contents
  * Both inclusion-exclusion formulas for a nonempty-row matrix covering
    all mandatory columns, including empty dimensions.
  * The source/sink DAG table, unique-source table, prescribed-sink table
    with indegree and monopoly statistics, and combined source/marked-sink
    table. All are ordinary decreasing recurrences, with complete zero,
    singleton and impossible-statistic conventions.
  * Exact graph cardinalities and nonnegativity for all four tables.
  * The flat-strong double sum, on n+1 labels with the deleted vertex fixed.

Principal source rows: lem:lift, prop:fmmdag, prop:fsclosed. This does not
expose the flat marked master, core inflation, tree-of-towers, full level
coefficient algorithm or layered memo evaluators. Those remain separate
principal-interface work, although their original proofs are preserved.

Reproduce with build_independent_interface.py using the recorded invocation
in refined_dag/BUILD_REPORT.json. On the capped server run
verify_profile_bundle.py refined-dag, with VERIFICATION_PLAN.json staged as
refined-dag-plan.json and the two similarly prefixed build/config inputs.
Locally validate with validate_independent_receipts.py and run
test_independent_receipts.py for this profile. Final combined Challenges
still require editorial docstrings and full all-principal scope review.
