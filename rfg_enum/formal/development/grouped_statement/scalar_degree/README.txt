SCALAR DEGREE-RESOLVED COVERAGE -- 2026-11-05 development record
=============================================================

The closed kernel sums over the number of surviving mandatory slots.
Optional slots remain available in every term. Each source contributes its
own binomial factor at its own requested physical degree; required sources
of degree zero contribute zero. There is no monomial dictionary, graph-count
operand, future-value callback or opaque coefficient evaluator.

All seven refined-lift clauses are retained, including shifts and every
off-column zero. The supporting proof establishes the full two-way contract
equivalence. The complete statistics/elections replacement retains all 24
fields and the same 36 principal roots (with the new equivalent package).

For f free slots, m mandatory slots, and source degrees d_i with required
flags b_i, the literal arithmetic kernel is

  Sum_{j=0..m} binomial(m,j)*(-1)^(m-j)
    * Product_i ([not b_i or d_i>0] * binomial(f+j,d_i)).

The row lift uses every source required; the exit lift uses f=0 and its
actual requirement predicate. Shifted degrees first check every base bound.
The proof transposes actual edge matrices, applies mandatory-slot inclusion-
exclusion, and groups equal-size subsets. Empty and impossible fibers are
included. The column clause retains every off-column zero, not just a total
degree. All seven clauses have a proved two-way bridge to the native contract.

Verification: ScalarDegreeChallenge is 127 physical lines / 5833 bytes,
with 3 exact targets and 24 actual computational definitions. The unchanged
official Comparator, Lean 4.35.0-rc3 default kernel, pinned NanoDa and actual
data-hole audit all pass. COMPILATION.json binds all ten new proof/audit
modules; EQUIVALENCE_DEPENDENCIES.json audits fourteen supporting roots.
Only the three permitted standard axioms occur. No native proof uses sorry.

build_program_interface_v9.py retains the actual source's local arithmetic
instance attributes. It changes no data body, target or permitted-hole rule.
The small positive/negative tests and tiny-matrix exhaustive checks can be
run with: python -m unittest test_scalar_degree_cover
  test_scalar_arithmetic_context test_scalar_degree_evidence
from the containing grouped_statement directory. validate_scalar_degree.py
checks the exact current source/report bindings and writes the full-candidate
validation at ../scalar_statistics/VALIDATION.json.

This arithmetic component is NOT another proposed registry entry. Whole-
paper readiness, final full-subject size compliance and clean CI remain open.
No proof export, server checkpoint, build cache or manuscript is copied here.
