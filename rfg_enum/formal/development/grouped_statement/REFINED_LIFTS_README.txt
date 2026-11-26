EXACT DEGREE-REFINED COVERAGE AND PHYSICAL EXIT LIFTS
===================================================

Verified mathematical scope
---------------------------
refined_lifts/RefinedLiftChallenge.lean is 322 physical lines / 11888 bytes,
with nine proposition targets and zero unspecified computational definitions.
The unchanged official Comparator, Lean 4.35.0-rc3 default kernel and pinned
NanoDa pass. The actual data audit checks 58 definitions. Exact source binding
and all 15 corrupted-receipt controls pass. Only the three permitted standard
axioms occur. This independently exposes the formula content of lem:reflift,
not the separate exact full-key level table or layered memo implementation.

The polynomial is literal
-------------------------
A polynomial is a finite list of integer-weighted exponent vectors. Equal
monomials may occur repeatedly and coefficient extraction ADDS their weights.
Multiplication adds each source's exponent separately. Subtracting one removes
the empty monomial algebraically, not an arbitrary entry from a dictionary.

The displayed source-degree formula is exactly
  Sum_{Z subset rows} (-1)^(rows-|Z|) P_Z^a (P_Z-1)^b,
  P_Z = Product_{s in Z} (1+x_s).
Zero extension embeds precisely the selected source variables. Its coefficient
at a complete degree vector is the cardinality of actual bipartite edge sets
using every source, hitting every mandatory target, and realizing every
specified physical source degree. Free targets need not be hit. The formula
retains repeated degrees; it does not collapse them to total edge count.

The transposed formula tracks CHILD vertices emitting into PARENT target
slots. Every parent slot is hit; a settled child must emit an exit, while a
pass-through child may emit none. For v allowed slots, a child's one-column
coefficient is binomial(v,j), except that settled children exclude j=0 and
all exponents outside that child's column must be zero. The complete signed
source-use sieve counts the actual physical exit relation in that direction.

Mapping exponent vectors by d -> base+d counts exactly the fibers after
adding already accumulated core degrees. It loses no individual degree.
Degrees add across disjoint physical target interfaces. Thus the same
formula can be iterated along an exit chain without replacing physical arcs
by the augmented return placeholder.

The own-escape law is explicit too. A free with zero internal non-return
degree must take its own escape; all other escapes are optional. If z frees
are forced among f total frees, exactly choose(f-z,s-z) escape assignments
take s escapes, with value zero when s<z. Applying the same law within each
degree class gives the repeated-degree binomial factors. No search or stored
frontier values appear in these formulas.

Boundary and fidelity checks
---------------------------
All statements quantify over complete finite carriers and arbitrary degree
vectors, including empty source/target sets, no required target, zero degree,
impossible coverage, degrees above the total target count and impossible
escape totals. Coefficients equal Nat.card of literal edge/bit populations,
so their integrality and nonnegativity are consequences of the identities.
The direct degree bound is selected explicitly. Marks, hierarchy/return
contexts and full-key level-table conversion remain in their own interfaces;
this component does not silently claim to verify those algorithms.

Proofs bridge the original signed-monomial and physical matrix theorems to
ordinary cardinalities. The independent statement contains the polynomial
arithmetic and source-subset formula but no graph-enumeration listing. Its
finite subset listing is the explicit mathematical sieve, not a count oracle.
Three proof-only listing contracts used inside dependent definitions are
individually compared along with the package and generated proof auxiliaries.

Evidence and reproduction
-------------------------
COMPILATION.json records all four authored source/proof/root/audit modules.
The later inspector-only AUDIT_COMPILATION.json supersedes its inspector row
after adding explicit source helper contracts; neither raw report is edited.
validate_compiled_interface.py checks those latest source hashes plus the
independent exact-source, checker-pin, computational-hole and replay evidence.

Recreate with build_mathematical_interface.py and BUILD_REPORT.json's exact
invocation. On the capped server use verify_profile_bundle.py refined-lifts
with VERIFICATION_PLAN.json. Locally run validate_compiled_interface.py and
test_independent_receipts.py with --formal rfg_enum/formal and --profile
rfg_enum/formal/development/grouped_statement/refined_lifts.

The final comparison/data job peaked at 781606912 bytes; source compilation
peaked at 307478528 bytes. Every job used the hard 7500 MiB cap, no task swap,
at most 64 tasks and one enum compiler. Only current verification reports and
diagnostics were retrieved; proof exports and build caches stayed on .78.

Publication boundary
--------------------
This is not a separate registry entry, a final shared entry layout, whole-
paper closure or public CI. The tower census, flat marked master, full-key
level tables, focus-orbit/layered algorithms and grouped inverse-mass interface
still require the actual combined statements and checks. All 74 supporting
proofs remain. No paper asset, Python/OEIS data or release root changed; no
push, workflow dispatch or submission occurred.
