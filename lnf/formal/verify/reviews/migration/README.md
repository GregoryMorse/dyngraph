# LNF module-system migration: inputs and evidence

This folder holds the inputs, plan and evidence of the LNF module-system migration
(`MODULE_MIGRATION_PLAN.md`, steps M0 and M2-M6). The baseline is the legacy source
tree of commit `56f84426d6`, which passed the U3 full audit
(`verify/reviews/u3_20261114/`, 1,955 sources and 13,641 roots). That receipt
stays as history and is not relabelled.

## Baseline (M0, read-only, built on `.78` from the retained U3 build)

| File | Content |
|---|---|
| `fp_baseline_legacy.json.gz` | `tools/signature_fingerprint.py`. Signature record of all 42,721 LNF constants (26,447 public non-internal ones), the 13,641 ordered audit selectors and the 200 aliases. 0 proof-normalization failures. |
| `fp_baseline_legacy.log` | Summary of that run, with its cgroup limits. |
| `usage_legacy.json.gz` | `tools/module_usage.py`. For every LNF constant: the modules its type and value use, cross-module definitions used, same-module definitions in bodies and types, private references and the source range. |

## Plan (deterministic)

```
python tools/module_tighten.py plan --usage verify/reviews/migration/usage_legacy.json.gz \
  --fingerprint verify/reviews/migration/fp_baseline_legacy.json.gz --out verify/reviews/migration/plan.json \
  --exposure referenced --manual verify/reviews/migration/manual.json \
  --own-types verify/reviews/migration/own_types.txt --imports rule1 \
  --keep-public verify/reviews/migration/keep_public.txt
python tools/module_migrate.py render verify/reviews/migration/plan.json
```

`render` regenerates each file from its legacy bytes at the baseline commit. It
writes only:

- the `module` header;
- the import kinds;
- the explicit imports added for transitive uses;
- the section line;
- `@[expose]`/`@[no_expose]` prefixes on the planned definition lines.

Every other byte, including line endings, is the legacy file's.

### Manual inputs

Each manual input was found by a failing build, not by guessing:

- **`manual.json`** covers four kinds of case:
  - Two `@[no_expose]` definitions, whose bodies name private helpers.
  - `import all Init.Data.List.Sort.Basic` in the two review files. Their proofs unfold core `List.mergeSort`, whose body core does not expose.
  - No section for the executed audit scripts.
  - Plain imports for the `LNF.Audit` wrapper.
- **`own_types.txt`** lists 8 modules whose own public statements or `rfl`/`simp` lemmas unfold their own definitions. The definitions in those statements are exposed.
- **`keep_public.txt`** covers three files that re-declare a theorem identical to one in another file (Lean accepts the duplicate). The usage data credits the name to the other file, so these files keep the affected imports public.

### Exposure rule

A definition is exposed when another module refers to it (unfolding in a proof or
use in a body), or when it occurs in the statement of an externally used constant.
The rule is closed under same-module definitions used in exposed bodies. Files with
`deriving` handlers keep a blanket `@[expose] public section`, because derived
`DecidableEq` helpers take no per-definition attribute.

### Import rule (plan rule 1)

A `public import` covers what the file's public statements and exposed bodies
mention. All other legacy imports become plain `import`. No legacy import line is
removed. The root `LNF` and `AuditAliases` re-export everything.

### Declarations (plan rule 2)

No declaration was made `private`. In the module system that renames the constant
(`_private.<module>.0.<name>`), which would change names. Every theorem is also an
audit selector.

## Batches

`batches.json` lists four downward-closed batches of the local import graph:

| Batch | Contents | Files |
|---|---|---:|
| M2 | depth ≤ 50 | 536 |
| M3 | the closure of `LNF.Reducible.*` | 1,313 |
| M4 | the remaining library | 64 |
| M5 | root `LNF`, `AuditAliases`, `AuditPart01/02`, `Audit` | 5 |

A legacy file may import module files, so each intermediate state builds.

## Evidence

The results are in `MIGRATION_LOG.md`, and `MIGRATION_RECEIPT.json` records the
SHA-256 of every file below.

| Folder | Content |
|---|---|
| `evidence/` | Diagnostic builds and audits of the M2, M2–M3, M2–M4 and final states (`.78`). Also the migrated signature record with its comparison, and the axiom comparisons with U3 |
| `evidence/axiom_trace/` | Independent axiom traversal of the legacy and migrated builds. The Lean drivers are stored as `.lean.txt` because they are not library sources |
| `route_20261114/` | The full guarded route on the migrated tree: input snapshot, result, memory record, route and adapter reports, axiom logs, the U3 comparison and the retrieval hashes. Also U3's superseded report |

Recheck the receipt (no Lean runs):

```
python tools/migration_receipt.py --plan verify/reviews/migration/plan.json \
  --batches verify/reviews/migration/batches.json \
  --out verify/reviews/migration/MIGRATION_RECEIPT.json --check
```
