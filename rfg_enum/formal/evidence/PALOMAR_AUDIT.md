# Palomar audit — 2026-10-30

**NOT READY — REPAIRABLE. Not blocked only on public CI.**
The author requires all principal paper claims in the first registry entry.
That independent interface is unfinished. The original 74/74 proof ledger
remains closed; the migrated kernel/axiom audit and the current selected
interface's official Comparator/default-kernel/NanoDa checks now pass.
No repository creation, push, release, workflow trigger, submission or
registration has been performed.

## Scope and binding contract

Focused local repository: `D:/Source/Repos/dyngraph-enumeration`.
Original repository: `D:/Source/Repos/dyngraph`.
Baseline checkpoint: `549b8c0856ac53012a7a512120fd70f520208e0d`.
Baseline report SHA-256:
`87c73987353f85dca25a0537009227dcbda66a0c1f08b47d5d1091ac55561673`.
The baseline is preserved, not substituted for a migrated build.

Official pins inspected during this audit:

- Policy: `28bd48b9b71bbb2a82c718ce761d5a4220ef8e60`.
- Submission workflow: `14aa8d6b3c2f14a8540605e37144560b9a00e7e7`.
- Template: `2891de4c48955af824969a263d31b25e7a9a1406`.
- Metadata schema: `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`.

Continuation refresh (2026-10-30, recorded at 21:20 UTC): the live
[policy text](https://raw.githubusercontent.com/PalomarRegistry/PalomarPolicy/main/CONTRIBUTING.md)
still explicitly permits characterized implementation values supplied by Solution
(section 2.3), with the same Challenge size/import limits. The raw page did not
identify a new commit; the audited pins above are retained, not relabeled as fresh.

The checkout must be at most 500 MiB; every Lean source must use the module
system and have at most 10,000 lines. Independent Challenge is limited to
1,000 lines and 100 KiB and cannot import project proof material. The current
Challenge is 990 lines / 99,342 bytes, with only canonical Lean core imports. The largest
migrated Lean file is 9,000 lines. Final local structural results are recorded
separately and do not establish an immutable public snapshot.

## Evidence matrix

| Gate | Status | Evidence and scope |
|---|---|---|
| Original mathematics | PASS | All 2,984 original hashes, 93,883 baseline selectors and 74 original obligations preserved. |
| Migrated kernel | PASS | All 3,043 mathematical/interface/audit modules compiled under exact rc3 toolchain. `MIGRATED_KERNEL_REPORT.json`. |
| Complete migrated axioms | PASS | 112,057 actual declarations, including private auxiliaries; only propext, Classical.choice and Quot.sound. All 9,399 substantive ledger theorem names present. |
| Legacy-name reconciliation | PASS WITH EXPLICIT DRIFT | 85,002 literal matches; 7,484 exact private-qualified matches; 1,397 regenerated compiler auxiliaries. Complete actual audit replaces unstable selector printing, not mathematical proofs. No parent substitutions/dummy aliases. |
| Current independent interface | PASS FOR SELECTED SCOPE | All 214 selected theorems, including every Challenge helper, passed official Comparator, default kernel and NanoDa against actual Solution. `OFFICIAL_COMPARATOR_REPORT.json`. |
| Computational-hole scan | PASS | Only nine reviewed implementation holes in Challenge, each fully characterized by selected equations. Other data holes are forbidden; actual Solution and its full proof closure have none. All 49 selected implementations have complete constraints. `CONSTRAINED_DATA_HOLES.json` and `CONSTRAINED_IMPLEMENTATIONS.json`. |
| Whole-paper principal interface | FAIL — UNFINISHED | 43/74 original rows independently exposed/reviewed. Remaining principal families still need compact independent specifications. Coverage gate fails closed. |
| Metadata/disclosure | LOCAL VALIDATION REQUIRED AFTER FINAL SCOPE | Author-confirmed sole author, ELTE, MIT software/CC BY 4.0 paper and model roles retained. No human-expert endorsement inferred. |
| Former primary-text-dependent gaps | QUALIFIED DISPOSITION COMPLETE | Robinson 1973 dependency replaced by inspected 1970 source-layer text; unread 1999 citation removed, 2004 attribution limited to primary abstract. Not a claim to have obtained either missing text. |
| Literature/novelty | QUALIFIED REVIEW | 38 works/49 occurrences; bounded prior-art review. No global-first/full-text blanket claim. |
| Clean public CI | UNVERIFIED | Fresh serial workflow prepared, without restored proof caches. No authorized public snapshot or workflow run yet. |
| Official full Palomar workflow | UNVERIFIED | Pinned manual workflow with all-principal gate prepared. Local official CLI pass is not this public-snapshot mechanical report. |
| Public immutable artifact | UNVERIFIED | Repository/release identity and final public 40-character commit remain unresolved. |

## What the current interface actually exposes

The interface covers literal T1/T2 and return-edge semantics; SEM and reversal;
perturbations, cycle headers and SCC-entry/path splitting; labeled factors and
the loop-encoding bijection; valid-header moments, inversion, endpoints and
sink-hop consequences; joint labeled recurrence tables; actual cached
arithmetic evaluation and arithmetic/operand/bit-cost bounds; source/sink and
pointed-exit variants using the same reachable-table witness; and the sharp
2(m-1) edge bound with doubled-tree attainment. It now also covers full
hierarchy/decomposition and their payloads, detour traces in both directions,
contraction/uncontraction, peel, return composition, SESE and deletion;
actual source-SCC election semantics and the graph-count two-colour recurrence;
and the unique rational flat/return/block/all-root coefficient system. The
graph-defined inverse-mass recurrence, unique unpointed contraction, coverage
lift and flat-strong count are now independently exposed as well. The mass
interface includes relabeling, base cases, strict vertex decrease and a
nonincreasing total-mass bound, not a measured prefix or arbitrary kernel.
The standalone region-count formula and singleton seed are exposed, as is the
return-attachment equivalence in its exact resolved-target form: every escape
from each cone containing the attachment point returns to the old root.

The 214 selected targets include constraints and finiteness helpers. They are
not 214 newly discovered mathematical results. The full 74-row scope map is
in `INTERFACE_COVERAGE.json`; `PRINCIPAL_CLAIMS.json` groups it into 14 families.
The remaining grammar/lift statements,
equivariant/unlabeled Burnside systems, unlabeled all-valid/eleven-state species,
unique-entry, protected/equivariant inverse-contraction and refined interfaces are not
silently counted as exposed merely because the proof library compiles.

Current row mappings were checked against the actual manuscript statements,
not just the first displayed equivalence. In particular, the hierarchy's
domination/standalone/minimal-cycle clauses, both retained-vertex trace
directions for detours, and DAG/three-vertex election boundary claims are
selected independently. The original manuscript and Python counts are unchanged.

Forty-nine declarations are in `definition_names`. Forty-two have complete
value equations, Setoid relations, non-proof projections, population-cardinality
specifications or equality-decision constraints. Seven are exhaustive,
duplicate-free enumerators of explicitly fixed finite populations: their order
is deliberately unspecified. Their dependent types and selected exhaustiveness
clauses fix the populations, while independently selected permutation and
sum/product/cardinality invariance theorems prove that the order cannot affect
any count. None is an unspecified production algorithm or counting oracle.
Nine longer implementation bodies are left open only in Challenge, as allowed
by Palomar CONTRIBUTING 2.3. Their complete defining equations remain selected;
Solution supplies the concrete admission-free implementations. The fail-closed
scan rejects every unlisted data hole. No Comparator check was
patched, disabled or replaced by a custom equivalence heuristic.

The export-mode run now uses exactly the official compareIt's builtin,
theorem, permitted-axiom, primitive and definition root lists. Earlier
theorem-only export diagnostics were incomplete and are not passing evidence.
The bundled NanoDa and default kernel explicitly accepted the solution.

## Reproducibility and resource scope

`PORT_MANIFEST.json` records original/generated hashes, balanced split ranges
and exact visibility/name/proof-syntax edits. The full actual audit and every
substantive theorem are checked after import-all exposes private declarations.
Thirteen obsolete generated selector-printing diagnostic sources were removed
only after hash validation; no mathematical proof source was deleted. They
are reproducible from Git/generator history.

One compiler ran at a time on the authorized .78 server, under a hard 8 GiB
aggregate cgroup, no swap and bounded runtime, with prelaunch usage checks.
The final official comparison peak was about 0.60 GiB. No retired proof
session, automated checkpoint watcher or other server project was resumed.
Resumes reused only unchanged source/dependency closures built in this
publication workspace. Final public CI must be fresh.

## Submission fields and remaining actions

Repository/public immutable commit: unresolved; do not paste a draft SHA.
Project directory: `.`. Comparator: `comparator.json`.
Metadata: `formalization.yaml`. Claim scope: all principal paper claims in
the first entry. Author/maintainer: Gregory Morse. Responsible-author
relationship: author-confirmed. License: MIT software, separate CC BY 4.0
manuscript. Classification: math.CO/cs.DM; MSC 05C30,05A15,05C20,68R10.
Prior registry ID: none established. No fabricated endorsement or DOI.

Next: complete the remaining independent mathematical interfaces within the
statement limits, rerun exact comparison and fidelity checks, finalize a clean
local commit, obtain public-push/release/workflow authorization, and require
the pinned full workflow's exact public-snapshot mechanical status to pass.
Registration remains a separate permanent publication decision after review.

**No submission performed.**
