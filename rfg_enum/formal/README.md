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

This project has three independent interfaces for one paper:

- Rooted enumeration and contraction normal forms: 1,000 lines.
  [Registered entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000054&version=1).
- Every-root structure/species and the flat-strong DAG formula: 998 lines.
  [Registered entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000104&version=1).
- Inverse-contraction recurrences and root elections: **991 lines**.
  [Current Elections inputs and evidence](palomar/ELECTIONS_RELEASE.json).

All three Challenges are below 100 KiB. Elections is the third interface, not
a claim to register the other two again. Its Challenge, Solution and
Comparator are unchanged from the [mechanically verified Elections snapshot
`76643aeb6d`](https://github.com/GregoryMorse/dyngraph/tree/76643aeb6d23569d7ae78646be0b880b2fa8ffa8/rfg_enum/formal).
The [official reusable mechanical and rendering preflight](https://github.com/GregoryMorse/dyngraph/actions/runs/47641127155)
checked that snapshot, not the controller commit hosting the workflow.
The December 7 Palomar submission also passed mechanical verification on
that snapshot. The current documentation and metadata are revised for a
new submission; the earlier pass is not a pass of a different commit,
a general project CI result, or a registration.

The [three-interface coverage ledger](REFEREE_INTERFACE_COVERAGE.json) maps
44 original rows to principal packages across the three entries and 30 to
fully verified supporting results. It preserves all 74 proof rows; it does not
claim that Elections independently states all 74. Its original interface
hashes and the audit of 143 native paper-proof links describe the older
referee-release snapshot. They are not the current Elections input hashes.
The extra self-core and older refined algorithms remain supporting results.
No OEIS value or counting program changed.

The [release guide](palomar/README.txt) separates the exact Elections
verification from the original referee-release evidence and separate clean
project CI. No audit here is human endorsement or certification of a
Python runtime.

Challenge files are untrusted problem statements. Their designated proof and
fully characterized value placeholders are not proofs or native admissions.
The separate Solution values/proofs must satisfy the complete specifications,
pass the permitted-axiom audit and be accepted by both kernels.

## What the Elections statements count

The names below are in the `ReducibleFlow.Statement` namespace of
[the submitted Challenge](development/referee_revision/RefereeArithmeticChallenge.lean).
A valid root is one from which the flow graph collapses to a point under
T1/T2 (remove self-loops and contract a non-root vertex with a unique
predecessor into that predecessor).

The recurrences replace a scan over edge sets by computations on
smaller vertex partitions or permutation-orbit sets. The weighted
versions retain the choices of outgoing edges that would be lost if
one counted the contracted graphs without weights.

### Elections on a digraph

A source strongly connected component (SCC) has no incoming edge from
another SCC. Choose one vertex in each source SCC, add a fresh root with
an edge to each chosen vertex, and test collapse from that fresh root.
The fresh root has no incoming edge. **Some** means that at least one such
assignment succeeds; **every** means all such assignments succeed.
The counted objects are digraphs, not assignments: a graph that admits
several successful assignments still contributes once.

`publication_some_components` and `publication_every_components` give
local tests. In either mode, all edges into a non-source SCC from other
SCCs must land at the same vertex, and the induced SCC must collapse
from that vertex. A source SCC must have at least one valid root in the
some mode, and every vertex must be a valid root in the every mode.

`publication_labeled_elections` counts the qualifying loopless digraphs
on a prescribed set of labels. Its two tables use ordinary and correction
component factors; the empty graph contributes one, and any nonempty
component inventory must fit on the given vertices.
`publication_producers_primitive` identifies the compiled strong-component
counts with the corresponding graph populations for the given cycle word.
`publication_producers_fixed` counts qualifying labeled loopless digraphs
fixed by a prescribed permutation. The permutation fixes the graph as
an edge relation; it need not fix a witnessing header assignment.
`publication_producers_classes` gives the Burnside numerator: dividing
by `n!` gives the number of isomorphism classes of qualifying digraphs.
Its loop-allowed variant permits all invariant choices of loops (one binary
choice per vertex orbit); T1 deletes loops without changing eligibility.

### Prescribed roots versus the exact distribution

For `0 <= s <= n`, the moment `R_s(n)` counts labeled loopless
strongly connected digraphs in which **every vertex of one fixed size-s
subset** is a valid root. There may be other valid roots. In contrast,
`N_j(n)` counts the same kind of digraphs with **exactly j valid roots**
anywhere in the vertex set.

`publication_moments_binomial` double-counts graph/subset pairs:
`binom(n,s) * R_s(n) = sum_j binom(j,s) * N_j(n)`.
`publication_moments_inversion` recovers the whole `N_j(n)` distribution,
including `j=0`. The endpoints are the one-prescribed-root count at
`n>=1` (`publication_moments_one_root`) and the all-root count
`R_n=N_n` (`publication_moments_all_roots` and
`publication_moments_everywhere_class`). Summing the distribution gives
the total number of strong digraphs (`publication_moments_total`);
inclusion-exclusion gives the some-root count
(`publication_moments_somewhere_count`). The
`publication_moments_no_single_header` and
`publication_moments_singleton_class_empty` results give `N_1(n)=0`
for `n>=2`; a one-vertex graph is not subject to that exclusion.

### Weighted inverse contractions

Give each labeled vertex `v` a nonnegative integer mass `w_v` and
outgoing-edge capacity `q_v = 2^w_v - 1`. Each edge from `v` contributes
the factor `q_v`; multiply over the edges and sum over the graphs.
`publication_mass_recurrence` gives this weighted count for loopless
strongly connected digraphs with at least one valid root. It applies for
at least two vertices: a signed directed-cycle term is combined with
the partition and subset sum for proper inverse contractions.
`publication_mass_recurrence_decreases` ensures every contributing
quotient is smaller. `publication_mass_recurrence_singleton` gives 1
for one vertex regardless of capacity. `publication_mass_recurrence_unit`
and `publication_mass_unit` recover the ordinary some-root count with
capacities 1, or equivalently masses 1.

`publication_two_root_recurrence` uses the same edge weights but requires
collapse from **two distinct prescribed vertices** `a,b`, not exactly
two valid roots. The partition/subset sum uses the constraints for these
protected roots, with the terminal fan term below. The evaluator counts
this population for arbitrary finite labels
(`publication_two_all_labels`); with masses 1 and `n>=2` it gives
the second moment `R_2(n)` (`publication_two_second_moment`).

### Gamma counts and the determinant

Fix a permutation of the finite vertex set. Its vertex orbits have
positive lengths (periods), and each is assigned a list of positive
integer payload entries. `publication_gamma_recurrence` sums weights
over the **invariant loopless strongly connected digraphs with some
valid root**. For a present orbit of edges of length `L` with source
vertex orbit of period `p`, its factor is `2^k - 1`, where `k` is the
sum of `gcd(d,L/p)` over the source payload entries `d`.
Absent edges contribute 1. This is a weighted fixed-graph census, not
an isomorphism-class count. The recurrence for at least two physical
vertices has a signed equivariant cycle term and a sum over proper
contractions of the orbit set. `publication_gamma_decreases` gives
the strict decrease of that set. With payload `[1]` on every orbit,
`publication_gamma_unit_census` gives the ordinary fixed-graph count.

`publication_producers_gamma` compares the recursive evaluator with
the numeric census on the cycle model encoded by a list of
(period, payload) pairs. For this comparison **every listed period is
positive and every listed payload is nonempty with positive entries**.
This condition is stronger than positivity of payload entries in the
physical recurrence. The evaluator returns 0 on the empty vertex set
and 1 on a one-vertex set on its valid domain.

`publication_determinant` evaluates the root-deleted weighted
matrix-tree minor: its determinant is the sum of weights of directed
trees oriented out from the specified root. Only listed vertices may
serve as parents; each non-root vertex has one parent, and every
vertex is reached from the root. The edge from a parent of period
`p` to a child of period `c` has weight zero unless `p` divides `c`;
otherwise the weight is `p * (2^k - 1)`, where `k` is the sum of
`gcd(d,c/p)` over the parent's payload entries `d`. The parent list is
duplicate-free, periods are positive, and all listed payload entries
are positive. The determinant is nonnegative, and is zero if the root's
period fails to divide a vertex
period. `publication_gamma_matrix_tree_determinant` identifies the
particular minor in the inverse-contraction kernel with this tree sum:
excluded parent vertices remain in the population as possible
children, not as permitted parents.

### Terminal fans

Fix distinct vertices `a,b`. A terminal graph is loopless and strongly
connected, collapses from both `a` and `b`, and every other vertex
initially has at least two distinct predecessors. These graphs form
the terminal contribution to the two-root recurrence; the conclusion
does not apply to the entire two-root population.
`publication_terminal_fan_structure` proves that `a,b` each have
indegree one, all other vertices have indegree two, and collapse is
possible from **every** vertex. `publication_terminal_fan_count`
counts these labeled terminal graphs with `a,b` fixed:
`(n-2)! * 3^(n-2)`, including the single directed two-cycle at `n=2`.
`publication_terminal_fans_recurrence` refines the weighted count
by prescribing the unique predecessor of `a`. It sums a flat fan
term and replacements involving strictly smaller anchored blocks
(`publication_terminal_fans_decreases`). Summing over predecessors
gives the total terminal weight (`publication_terminal_fans_total`).

## Historical large-source control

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

## Historical single-interface coverage

The **43/74** figure in `PRINCIPAL_CLAIMS.json` and
`INTERFACE_COVERAGE.json` records the original effort to fit every principal
claim into a single independent Challenge. It is not a gate for the current
three-entry release, whose 44 principal and 30 supporting rows are described
above. Verification receipts for the old single-interface designs, and the
pre-render `ACTIVE_RELEASE.json` and `REFEREE_RELEASE.json` pair, stay
bound to their original inputs. On that exact historical snapshot,
`python -m rfg_enum.validate_referee_release` checks the frozen local/server
evidence; it does not validate the current Elections submission against
those older source hashes.

The complete corpus also covers 37 catalog interfaces, five mathematical
source-domain Python program ports and 17 related interpretations. This does
not certify CPython, its ABI, hostile inputs, unrelated OEIS interpretations
or independent human peer review.

The two former primary-text-dependent attribution gaps have been dispositioned
in the manuscript and citation ledger; no unread full text is called inspected.
Clean project CI and Palomar submission checks remain separate. Elections
has not been registered; the public Rooted and Structure registrations are
listed above.
