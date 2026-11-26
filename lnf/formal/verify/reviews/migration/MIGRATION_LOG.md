# LNF module-system migration log (2026-11-14)

This log records the checked migration of all 1,918 LNF Lean sources from legacy
headers to the Lean module system, under Lean `v4.35.0-rc3`. It follows
`MODULE_MIGRATION_PLAN.md` (steps M0 and M2–M6) and
`verify/reviews/OPUS_MODULE_MIGRATION_HANDOFF_20261114.md`.

- **Baseline:** the legacy tree of `56f84426d6`, which passed U3. U3's receipt
  (`verify/reviews/u3_20261114/`) stays as history and is not relabelled: it covers
  the legacy hashes only.
- **Inputs, plan and commands:** see `README.md`.
- **Per-file record:** `MIGRATION_RECEIPT.json`. For every file it records the legacy
  and migrated SHA-256, line counts, batch, import kinds, explicit added imports,
  section form and the exposed or `no_expose` definitions.
- **Statements and proofs:** no statement, proof, name, namespace, universe, implicit
  argument or line ending changed. No `sorry`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by` or `extern` was added.

## Commits

| Commit | Content |
|---|---|
| `84ce687345` | Tooling, legacy baseline fingerprint and usage record, plan (no Lean changes) |
| `b470a0d5cb` | Batch M2: 536 files of dependency depth ≤ 50 |
| `583ec88e9e` | Batch M3: 1,313 files, the closure of `LNF.Reducible.*` |
| `79e5c9b503` | Batch M4: the remaining 64 library files |
| `f35f0eeac3` | Batch M5: root `LNF`, `AuditAliases`, `AuditPart01/02`, `Audit`. Also the audit-layout header gate, the `AUDIT_SPLIT.json` receipt and the `verify_remote.py` pin |

Each commit is downward-closed, so module files only import module files. Each
commit's LNF tree was checked hash-identical to a tree built completely on `.78`. The
M2, M2–M3 and M2–M4 states are under `evidence/state_*`; M5 is under `evidence/final_*`.
Every state built all 1,917 compiled modules, including `AuditAliases`, and executed
both audit parts. Each state was compared root by root against the U3 axiom logs and
passed (`evidence/state_*_axiom_compare_part0*.json`).

In the intermediate states the root and `AuditAliases` are still legacy. A legacy file
importing module files loads all module data, so the legacy `AuditAliases` exceeds the
diagnostic builder's `-M 1024` Lean allocation limit. The builder retried it at
`-M 4096`, the allocation limit of the checker route, inside the same 7.5 GB cgroup.
The first, failed attempts are kept in `state_*_build_full.log`.

## The migrated form

| | Count |
|---|---:|
| Module files | 1,918 (0 legacy, 0 blocked; `verify/reports/MODULE_MIGRATION_INVENTORY.json`) |
| Legacy import lines | 4,684. 650 are plain `import`; the rest are `public import`. None removed |
| Explicit imports added for transitive uses | 692 (598 plain, 94 public) |
| `import all` | 2, both of core `Init.Data.List.Sort.Basic` (see below) |
| Sections | 1,886 `public section`; 29 `@[expose] public section` (files with `deriving` handlers); 3 none (executed audit parts and wrapper) |
| `@[expose]` definitions | 1,724 in 661 files |
| `@[no_expose]` definitions | 2 |
| `private` declarations added | 0 (plan rule 2: privatizing renames constants) |
| Largest file | `AuditPart02`, 7,145 lines (limit 10,000; target 9,000) |

### Exposure

The exposed set is closed under same-module definitions used in exposed bodies
(3,930 constants, 2,933 of them referenced across modules). Of these, 1,024 are
compiler-generated definitions with no source line: structure projections,
`casesOn`, `ctorIdx`, `noConfusionType` and derived instances. They take no attribute.
Definitions without `@[expose]` keep their bodies private to their module; theorem
proofs are never exposed.

### Manual decisions

- **`@[no_expose]`:** `LNF.Irreducible.toNJungle` and `LNF.Reducible.repeatedQueryBodyRows`. Their bodies name private helpers, so they cannot be exposed without renaming those helpers.
- **`import all Init.Data.List.Sort.Basic`:** in `LNF.RepairStageReview` and `LNF.DeletionReleaseReview`. Their proofs unfold core `List.mergeSort`, whose body core does not expose. The import is not re-exported.
- **Kept public:** three files keep all their imports public (`keep_public.txt`). Each re-declares a theorem that another file also declares; Lean accepts the identical duplicate.
- **Own-type exposure:** in the 8 modules of `own_types.txt`, the module's own public statements unfold its definitions. Exposure was decided by failing decoupled builds, not by guessing.

## Statement preservation (evidence 3)

`evidence/fp_compare.json` compares `evidence/fp_migrated.json.gz` with
`fp_baseline_legacy.json.gz`. Result: **ok**.

- **26,447 public non-internal signatures** (kind, universes, normalized type,
  protected/instance flags, reducibility, inductive shape): none missing, none changed,
  none moved, no new public declarations.
- **13,641 audit selectors:** all present and unchanged, in the identical order. All
  200 alias pairs are present.
- **Allowed and listed:** 3 names are now module-private with identical signatures:
  - `LNF.Irreducible.wregL_ge.tsum_ind_one_eq_countP'`, a `where` helper of a theorem proof;
  - the equation lemmas `LNF.Irreducible.msortC.eq_def` and `List.mergeSort.eq_def`.
- **Allowed and listed:** 20 equation lemmas (`eq_def`) of definitions whose bodies are
  no longer exposed are now module-private in their defining module. Lean realizes these
  reserved names on demand. Their statements equal the baseline after mapping private
  names to user names. Every auxiliary they mention (the definition's `match_1`) is the
  private form of a baseline constant with the same kind, universes and statement.
  Their parent definitions are public and unchanged.
- **Informational:**
  - value hashes differ for 2,277 constants (proof terms and auxiliary naming);
  - 6,384 internal compiler auxiliaries, such as matchers and abstracted `_proof_i`
    lemmas, became private together with their non-exposed bodies or theorem proofs;
  - 44 internal auxiliaries are no longer generated.

The normalization replaces proof subterms by their propositions, with local definitions
substituted and binder names inside propositions erased. This is needed because the
module system abstracts proofs inside public statements into auxiliary `_proof_i` lemmas.

## Complete axiom audit (evidence 2)

Both audit parts were executed on the final tree and compared root by root with the
U3 logs. The comparison is in `evidence/final_axiom_compare_part0{1,2}.json`; the logs
are `evidence/final_AuditPart0{1,2}_axiom_audit.log.gz`.

All 13,641 roots are present exactly once, in the legacy order. 13,631 have identical
axiom sets. None gains an axiom, and none uses anything outside propext,
Classical.choice and Quot.sound.

Ten roots now depend on `[propext, Quot.sound]` instead of
`[propext, Classical.choice, Quot.sound]`:

- **Part 01:** `collapse_typ_irreducible_iff_ent`, `entEdge_collapse`, `entEdge_step`,
  `foldl_typ_ent_iff`, `step_ent_self`, `step_typ_header_iff`, `step_typ_irreducible_iff`.
- **Part 02:** `Havlak.step_ent_eq`, `Havlak.step_typ_h`, `ent_nodup_foldl`.

All are in `LNF.Irreducible`. An independent traversal found the cause in the proof
terms, not in how module mode reports axioms (`evidence/axiom_trace/`, run on `.78` under
the same cgroup limits). The driver imports the whole library as a legacy file, so it
reads every private body. It walks every constant reachable from a root through types,
values, constructors and recursors.

- **Legacy build (U3 oleans):** all ten roots reach `Classical.choice` through the core
  instance `Nat.instTransOrd`. The path is `Std.TransOrd.compareOfLessAndEq_…` →
  `Classical.not_not` → `Classical.propDecidable`.
- **Migrated build:** none of them reaches `Classical.choice`.
- **Controls:** `LNF.Irreducible.anc_cmp` (without choice) and
  `LNF.DeletionReleaseReview.actualDispatch` (with choice) agree in both builds.

The affected proofs are `simp only [step, beq_self_eq_true, if_true]` (for example
`step_ent_self` in `MarkingCollapse.lean`), and `beq_self_eq_true` needs an
`EquivBEq Nat` instance. In the legacy build, instance synthesis chose
`Std.LawfulBEqOrd.equivBEq`, built from `Nat.instTransOrd`. In the module build it chose
`Std.instEquivBEqOfLawfulOrderBEqOfIsPreorder`, built from `Lean.Grind.instIsPreorderNat`
(`trace2.log` lists the direct constants of both proofs). The body of `step` is identical
in both builds, and the statements are unchanged (evidence 3).

## Full guarded route (evidence 1, 4)

The full guarded build, axiom and completion route ran once on the migrated tree of
`f35f0eeac3`, on `.78`, from 05:31 to 05:57 UTC. Its evidence is in `route_20261114/`.
The route was the U3 route:

- `run_audit.py` (`run_audit.py.txt`, which differs from U3's only by reading the packet
  name from the snapshot);
- `tools/verify_remote.py --require-complete all`;
- the unchanged `check.py` and `verify_serial.py`;
- the `audit_layout.py` pin of M5.

The input packet holds U3's list of 2,419 files at that commit (`INPUT_SNAPSHOT.json`).
The two local paper sources are checked against `claims.json`'s `papers_sha256`.

| | Result |
|---|---|
| Unit | `lnf-mig-route-20261114-f35f0eeac3`. `MemoryMax=7499997184`, `MemorySwapMax=0`, `TasksMax=64`; result success, exit 0 |
| Inputs | all 2,419 hashes verified before and after the run; 0 cached modules reused |
| Lean | `4.35.0-rc3` (`470d5ce1`) |
| Memory | peak 1.54 GB (kernel), no memory events |
| Outcome | `ok`, `stage: passed`, verifier exit 0 |
| Sources and roots | 1,955 sources, 13,641 roots |
| Paper gates | red and irred fully verified. Red: 66 verified, 7 evidence-checked, 3 out of scope. Irred: 101 verified, 8 evidence-checked, 2 out of scope |
| Report | `verify/reports/verification_report.json`, SHA-256 `526ca627…` |
| Freshness | `tools/verification_receipt.py`: `hash_matched_full_audit: true` |

The new report's `source_sha256` matches the working tree for all 1,955 sources. Exactly
the 1,918 migrated files differ from U3. Its selectors are U3's, in the same order. Its
ledger-tool hashes differ from U3's only in `audit_layout.py`, the M5 re-pin. The
claims, paper hashes and claim counts are unchanged.

The route's axiom logs are byte-identical to the diagnostic final build's. Compared with
U3 (`route_20261114/axiom_compare_u3_part0{1,2}.json`), they give the same result as
above: no root missing, extra or reordered, no axiom gained, and the same ten strict
subsets.

U3's report is kept as `route_20261114/previous_verification_report_u3_20261114.json`
(SHA-256 `b94b431d…`). `LNF/AUDIT_SPLIT.json` records the route as
`last_full_verification` and keeps U3 under `previous_full_verifications`. U3 covers the
legacy hashes only.

## Receipt (evidence 5)

`MIGRATION_RECEIPT.json` is produced by `tools/migration_receipt.py`. For each of the
1,918 files it re-renders the file from the baseline blob under `plan.json` and requires
the working tree to be byte-identical. Independently of the renderer, it also checks
that:

- the body is the legacy body except for the planned visibility attributes;
- every legacy import and leading comment is kept;
- line endings are unchanged.

It records the hashes of the evidence files. `--check` recomputes it.
