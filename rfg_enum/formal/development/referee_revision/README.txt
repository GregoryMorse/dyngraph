REFEREE-REPAIRED INDEPENDENT INTERFACES
====================================

These three standalone Challenge files import only the pinned Lean/Mathlib
base, not the enumeration library or one another. Their eight shared graph
and T1/T2 definitions are literal copies of one common block. Solutions
import the retained, fully proved enumeration library. Challenge-only sorry
placeholders are problem statements, not proof evidence.

Registered mathematical assertions are named theorems: five rooted claims,
eight structural headlines and two structural boundary theorems, and 34
arithmetic/counting headlines plus two arithmetic boundary theorems. Generated
recursors and private proof obligations are not advertised principal claims;
every such source proposition is mapped to audited native support instead.
Ordinary, explicitly written helper theorems are separately listed comparison
targets: the official Comparator compares their statements rather than asking
the Challenge to repeat their proofs. AUDIT_PLAN.json distinguishes these
supporting comparisons from the named principal packages.
Three index bounds that were formerly compiler-generated are now explicitly
named theorems in the independent Challenge and native arithmetic model.
This keeps every comparison target renderable without comparing fewer claims.
InspectRefereeHelperTargets checks their real
theorem kinds, exact full types, universe parameters and native axioms before
comparison; the full native proof bodies remain in both kernel checks.
PublicationArithmeticModels is imported fully only in native audit/export
contexts, never in an independent Challenge. No generated declaration name
or meta workaround is used as a registered target. Older receipts remain
evidence for the historical snapshot, not for the renamed interface.

The flat-strong statement includes its DAG source/sink recurrence and final
integer formula, and asserts that this program counts the specified graph
family. The extra older self-core program certificate is fully proved
supporting material, following the referee's alternative to a count-only
placeholder. No original paper row or exact OEIS family certificate is lost.

The six-stage arithmetic data type carries all 91 defining equations. A
whole-value implementation port must inhabit that independent type. Its
complete native satisfaction and full-value uniqueness are checked; each
principal claim is then stated and compared separately as a named theorem.
The only cross-port dependencies are the arithmetic record's five explicitly
specified literal carrier records and its explicitly specified factorial,
election-mode selector and cyclic-permutation programs. The selector's own
complete predicate also depends explicitly on the source-SCC setoid.
Self-reference and cycles are rejected. Ordinary finiteness instances elaborate to named supporting
theorems, never unconstrained computational inputs.

The rooted profile constructors keep their concrete computational bodies.
One named equation package fixes every bound and multiplicity, the anchor
selection's finite value, and both coordinates of the cycle successor.
Their complete native satisfaction and function-level uniqueness are audited.
The flat-strong package separately states its program equation as well as
its graph-counting theorem; the implementation is not pinned merely by a count.
Five elementary structural series programs retain concrete computational
bodies and are fixed by complete recurrence contracts, including every
boundary case. Native satisfaction and full-function uniqueness are proved
for each. Compiler-private pattern-matcher names are not a mathematical
interface and need not be copied into an independent Challenge.

Verification stages (success is determined by reports, not by this README):
1. Fresh enumeration source build with Lean 4.35.0-rc3 and all nine dependency
   revisions fixed by lake-manifest.json. Exact-revision dependency caches may
   be reused; enumeration proof outputs must be generated from these sources.
2. Compile current Challenges/Solutions and unchanged strict inspectors;
   compare every explicit declaration's canonical type/universe parameters.
3. Inspect every computational body, every typed specification/uniqueness
   theorem, every generated supporting proposition and the dependency DAG.
4. Run the unmodified pinned official Lake Comparator with Lean's default
   kernel and pinned NanoDa on complete exports, including native support.
5. Check RefereePublicationScope: the named interfaces plus the explicitly
   retained support reconstruct the complete original paper specification.
6. Recheck the canonical Lake layout and every configured source hash, and
   validate the 74-row crosswalk (44 principal, 30 verified supporting rows).

The .111 runner uses one compiler, a hard 8-GiB cgroup limit, zero swap, at
most 64 tasks, a 1-GiB stack ceiling and bounded commands. A time-limit or
resource failure is not promoted to a proof pass. Only source-matched passing
reports can select palomar/REFEREE_RELEASE.json via ACTIVE_RELEASE.json.
The previous LINKED_RELEASE.json and original checker receipts remain
historical evidence and are not rewritten as checks of new source bytes.

For a normal toolchain installation, the selected release target is
`lake build EnumReferee` from rfg_enum/formal. To run the full original corpus
including its report-writing Audit module, first create the output directory
with `mkdir -p .lake/publication-port`, then run
`lake build DyngraphFormal EnumReferee`. The full-build runner initializes
that output directory itself. Original proof/audit bytes are unchanged. On limited
machines use a hard OS memory limit and the documented serial runner rather
than allowing several compiler processes to consume the same budget.

Evidence, when complete, is in evidence/REFEREE_VERIFICATION_REPORT.json,
evidence/FINAL_LAKE_BUILD_REPORT.json and the source-hash module receipts.
The local gate is `python -m rfg_enum.validate_referee_release` from the repo
root. This does not push, dispatch public CI, submit Palomar or imply external
acceptance. The manuscript remains private and outside code artifacts.
