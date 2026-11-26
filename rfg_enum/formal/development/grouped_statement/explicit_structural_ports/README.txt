INDEPENDENT STRUCTURAL ENTRY -- verified candidate, 2026-11-06
===========================================================

StructuralPortsChallenge.lean: 995 physical lines, 45,794 bytes.
The unmodified official Comparator, NanoDa and Lean 4.35.0-rc3 default
kernel accept this exact candidate. See OFFICIAL_COMPARISON.json and
../STRUCTURAL_ENTRY_VALIDATION.json. This is not public CI or editorial
approval, and does not finish the third entry or the full submission.

The eight principal fields are copied unchanged from the earlier structural
contract: every-root geometry; SEM/RET/SESE; sharp edge bounds and witnesses;
ordinary species; unique-entry species; support; rooted cycle index; closed
unpointed cycle index. The author approved keeping generic rooted closure/
gluing, decorated-region transfer, and generic finite-state recognition as
fully verified support. PublicationStructurePackages proves the exact iff
reconstructing all eleven original fields from principal plus support.

Eight named record values have explicit, independent total specifications.
All have native satisfaction and complete uniqueness proofs. Five are whole
value holes; finListing, permutationOrbitSetoid and sigmaListing keep their
literal computational projections with only their proof certificates open.
Their projections preserve normal definition-height metadata downstream.
The strict DATA_AUDIT distinguishes these two cases; no partial unregistered
computational hole is allowed. The seventeen additional support roots for
satisfaction, uniqueness and specification linkage are kernel-checked in the
Solution export. No graph-count or algorithm oracle is supplied.

Two standard Lean elaboration-cache resets preserve original module
boundaries for generated match auxiliaries. They clear only the local matcher
memo table. They do not change a constant, theorem type, expression, axiom,
kernel, export or comparison rule. MatchCacheControls checks the mechanism.
No reducibility-hint rewriting, unsafe environment mutation or modified
Comparator is used. The Challenge imports only canonical Lean/Mathlib code.

Reproduce local evidence binding (no Lean compiler launched):
  python rfg_enum/formal/development/grouped_statement/validate_structural_entry.py

For full remote verification, stage the current plan's source modules and
the current Challenge, Solution, comparator, build report and typed native
binding report under their prescribed basenames; run
verify_structural_data_interface.py --plan structural-data-20261106-plan.json
under the existing one-compiler, <=8 GiB RAM, no-swap and bounded-time guard.
The plan is VERIFICATION_PLAN.json. No build caches or proof exports belong
in this directory or in publication artifacts.
