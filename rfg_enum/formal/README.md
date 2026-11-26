# Exact enumeration of reducible flow graphs and root elections

Authoritative Lean project for `rfg_enum` in the `dyngraph` monorepo, pinned to
Lean 4.35.0-rc3, commit `470d5ce1400764999581fd26d5d72b00d990b0f4`.
Software and proofs are MIT. Manuscripts are maintained privately and are not
included in this project or its code artifacts. This subdirectory contains no
BFS/LNF projects, compiled proof outputs or checkpoint archives.

This replaces the old `enum_paper/formal` working tree. Its previous sources
remain in Git history; only exact certificate metadata and validation receipts
are retained here. See `RELOCATION.md` for the source-hash lineage checks.

## Current compact interfaces

Start at [the active release pointer](palomar/ACTIVE_RELEASE.json), not the
frozen older `LINKED_RELEASE.json`. It selects the referee-repaired profiles
and their exact source/configuration/metadata hashes:

- Rooted enumeration and contraction normal forms: 1,000 lines.
- Every-root structure/species and an explicit flat-strong DAG formula: 998 lines.
- Inverse-contraction recurrences and root elections: 970 lines.

All three are below 100 KiB. Five rooted, eight structural and 34 arithmetic
headline results are named theorems. Arithmetic retains every one of its 91
data equations, with readable `Values` abbreviations and literal singleton
subtype notation. Its six data stages, full-value uniqueness and checked
dependency DAG are unchanged mathematically. Three generated bounds lemmas
are supporting targets only, with strict theorem-kind/type/universe/axiom
checks. The extra self-core and older refined DP algorithms remain fully
verified supporting material, not count-only principal placeholders.

[The current coverage ledger](REFEREE_INTERFACE_COVERAGE.json) preserves all
74 original statements and proofs: 44 represented by principal packages and
30 supporting library results. The supplement's `PAPER_FORMAL_MAP.json`
provides reviewed semantic links to native mathematical proofs, with multiple
links for compound statements. A separate Lean audit checks all 143 distinct
selected declarations and records their complete types and axiom closures.
The original 37 exact-family certificates and counting programs are retained;
no Python enumerator or OEIS value changed in these presentation repairs.

From the monorepo root, run `python -m rfg_enum.validate_referee_release`.
This fail-closed check requires current source-bound full audits, complete
official Comparator/default-kernel/NanoDa checks, and the canonical pinned
Lake proof build. Evidence is in `development/referee_revision/evidence/`.
Old generation receipts and grouped-statement comparisons are historical,
not evidence for changed sources. See [the release guide](palomar/README.txt).

Public-commit CI, the monorepo checkout-size gate and three registry
registrations remain separate publication gates. No local report claims
registry acceptance, human endorsement or certification of a Python runtime.

Challenge files are untrusted problem statements. Their designated proof and
fully characterized value placeholders are not proofs or native admissions.
The separate Solution values/proofs must satisfy the complete specifications,
pass the permitted-axiom audit and be accepted by both kernels.

Historical large-source control:

The [development statement](development/whole-paper-interface/STATUS.txt)
independently exposed and reviewed 74/74 principal rows, with 1761 selected
theorems and 650 constrained implementation selections. Its exact-source
Comparator/default-kernel/NanoDa reports are committed beside it. It is
**not submission-ready**: its reconstructed 25,813-line / 1,662,583-byte
statement exceeds the independent-statement cap. It is now stored in three
sub-9,000-line development modules; `SOURCE_SPLIT.json` authenticates exact
reconstruction of the previously verified flat input. Those local imports
are development scaffolding, not a way around Palomar's statement cap.
The historical comparison receipt does not certify the new modular layout.
All three parts and the wrapper passed pinned Lean statement elaboration;
see `evidence/SOURCE_SPLIT_FRONTEND_REPORT.json`. That is not a fresh
Solution/Comparator/NanoDa replay and does not close the publication gate.
The root 43-row pair and its
earlier reports below remain unchanged. Their historical flags are not
upgraded by the selected release's separate, fresh verification evidence.
The library includes proof-only subtype and pointwise equality repairs, recorded in
`PORT_MANIFEST.json`; the earlier root reports are historical control evidence.

## Verified mathematics and migration

The unchanged original baseline covers 2,984 modules, 93,883 audited selectors
and all 74 manuscript obligations. Its checkpoint is
`549b8c0856ac53012a7a512120fd70f520208e0d`; its report SHA-256 is
`87c73987353f85dca25a0537009227dcbda66a0c1f08b47d5d1091ac55561673`.

The separate module-system migration has now passed a complete kernel build:
3,043 mathematical/interface/audit modules, with a private-inclusive axiom
scan of 112,057 actual declarations. Only `propext`, `Classical.choice` and
`Quot.sound` occur. All 9,399 substantive theorem names in the original
74-row inventory are present. Evidence is in `evidence/MIGRATED_KERNEL_REPORT.json`.
The original proof files were not edited. `PORT_MANIFEST.json` records source
hashes, split ranges and every visibility/name/proof-syntax repair.

Compiler auxiliary names are not stable under migration. Of the frozen
93,883 selectors, 85,002 match literally, 7,484 have an exact private-qualified
counterpart and 1,397 are regenerated compiler auxiliaries. The discrepancy
ledger is preserved; no missing auxiliary is replaced with a parent theorem.
The current audit checks every actual declaration, not only the old selectors.

```sh
cd rfg_enum/formal
python3 -B scripts/check_package.py --root . --lean /path/to/pinned/lean --require-cgroup --memory-mib 4096 --threads 4
```

This command starts fresh unless explicitly given `--resume`. Reuse is limited
to hash-identical source/dependency closures produced in this publication
workspace. Final CI is fresh, with no restored proof cache. One compiler runs
at a time; server verification uses an aggregate 8 GiB cap and no swap. Routine
Windows checks use the original repository's guarded memory runner; do not
perform the whole rebuild on the development computer.

## Historical control interface and comparison

The preserved historical `Challenge.lean` has 990 lines and imports only canonical Lean core
material, never this proof library. It exposes:

- literal T1/T2 and acyclic/return-edge reducibility, SEM, reversal, perturbations,
  cycle headers, SCC entries and path splitting;
- loop and entry-edge factors, encoding/decoding and their unlabeled identity;
- valid-header moments, inversion, endpoints, total mass and sink-hop consequences;
- joint labeled recurrence tables, their exact cached arithmetic algorithm,
  `100(n+1)^7` arithmetic-work and `62(n+1)^2` signed-bit bounds, and the
  indexed-RAM multiplication-dependent bit-cost bound;
- jointly constrained source/sink and pointed-exit recurrences with all boundaries;
- the sharp `2(m-1)` edge bound and its attainment by doubled trees;
- canonical hierarchy/decomposition, detour traces, contraction/uncontraction,
  peel, return composition, unique exits and deletion results, including the
  hierarchy's full domination/standalone/minimal-cycle payloads;
- source-SCC elections, DAG and three-vertex boundaries, and a complete
  two-colour recurrence with graph-defined kernels and all boundary cases;
- explicit flat, return-leaf and SESE-block populations, their unique rational
  generating-series system, and its all-root graph-count composition;
- unique unpointed contraction and the graph-defined inverse-contraction mass
  recurrence, including relabeling, base cases, strict vertex decrease and
  nonincreasing total mass;
- bipartite coverage-lift formulas via an exact population bijection, and the
  flat-strong count from actual DAG source/sink populations;
- the region-count sum over actual single-source cores and sink SCCs, and the
  exact resolved-target criterion for a fresh return attachment.

The official pinned-toolchain Comparator, default kernel and bundled NanoDa
replay have passed for all 214 selected theorems against the actual complete
`Solution` module. See `evidence/OFFICIAL_COMPARATOR_REPORT.json`. Every helper
theorem in Challenge is selected too. This is a real local/server official-CLI
pass, **not** the public-snapshot Palomar reusable-workflow report.

Forty-nine selected implementation declarations are listed in `definition_names`
because compiler metadata/proof witnesses can differ across independent
modules. They are not free oracles: selected equations specify every constructor,
every non-proof record field, exact finite population cardinalities, or the
correct decision of actual equality. Seven of these are complete duplicate-free
enumerators of explicitly fixed finite populations; only their order is left
unspecified. Selected permutation and sum/product/cardinality invariance theorems
show why that order cannot change the counts. They are not production algorithms
or free counting functions. The complete review is in
`CONSTRAINED_IMPLEMENTATIONS.json`; the data-hole scan is in
`evidence/CONSTRAINED_DATA_HOLES.json`. Nine longer implementations omit only their duplicate executable bodies in
Challenge, under Palomar CONTRIBUTING 2.3. Every complete defining equation is
still selected; Solution supplies admission-free concrete implementations. The
strict checker rejects data holes outside those reviewed names. Solution never
imports Challenge.

## Remaining publication gate

The author requires **all principal paper claims in the first registry entry**.
That scope is not yet fully exposed: **43/74 original rows** have independent,
reviewed interfaces. The remaining equivariant/Burnside, unlabeled all-valid,
unique-entry, protected/equivariant inverse-contraction and refined-distribution
interfaces are tracked in `PRINCIPAL_CLAIMS.json` and `INTERFACE_COVERAGE.json`.
The all-principal gate deliberately remains failing. The 74/74 original proof
ledger is not reopened by these distinct packaging obligations.

The complete corpus also covers 37 catalog interfaces, five mathematical
source-domain Python program ports and 17 related interpretations. This does
not certify CPython, its ABI, hostile inputs, unrelated OEIS interpretations
or independent human peer review.

The two former primary-text-dependent attribution gaps have been dispositioned
in the manuscript and citation ledger; no unread full text is called inspected.
Public repository creation/push/release, fresh public CI, the full official
Palomar workflow and final intake/registration remain separate authorized
actions. No such external write or submission has been performed.
