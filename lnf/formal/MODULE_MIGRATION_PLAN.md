# LNF module-system migration plan (2026-11-09)

Status (2026-11-14): **done. M0 and M1–M6 are complete, and evidence 1–5 passed.**
All 1,918 LNF files are modules: 0 legacy, 0 blocked. The record is in
`verify/reviews/migration/`:

- `MIGRATION_LOG.md`: results and commits;
- `MIGRATION_RECEIPT.json`: per-file hashes, exposure lists and evidence hashes;
- `route_20261114/`: the full guarded route on `.78`. 1,955 sources and 13,641 roots
  passed, with both paper gates true.

The legacy U3 receipt (`verify/reviews/U3_CLOSURE_20261114.md`) stays as history for
the legacy hashes. The temporary legacy-header exception in the repository `AGENTS.md`
is withdrawn, and new LNF files use the module header. Publication or Palomar
readiness is a separate claim and is not made here.

The sections below are the plan as written before the migration. The inventory table is
dated 2026-11-09. Refreshed before migration: `inventory_before_migration.json`. Current:
`verify/reports/MODULE_MIGRATION_INVENTORY.json`.

## Why this is needed

Lean `v4.35.0-rc3` rejects a `module` file that imports a non-module file:

    error: cannot import non-`module` LNF.Irreducible.DriverCost from `module`

This was reproduced on 2026-11-09 with both `public import` and `import all`.
Every LNF proof module is legacy, so no LNF file can adopt the `module` header
until all of its imports have. The migration therefore has to run **bottom-up
over the whole dependency closure**. Adding `module` to one file, or to all
files at once, is not a migration.

## Inventory

`python tools/module_inventory.py` writes `MODULE_MIGRATION_INVENTORY.json`
(read-only scan; the current snapshot is committed). It uses the unchanged
`check.dependency_sources()` closure.

| | count |
|---|---:|
| Modules in the closure | 1,839 |
| LNF modules | 1,802 (292,858 physical lines) |
| `LNF.Reducible.*` | 1,600 modules, 228,006 lines |
| `LNF.Irreducible.*` | 107 modules, 27,327 lines |
| Other `LNF.*` top-level modules | 90 (including root `LNF`, `Audit*`, `Evidence`) |
| `witnesses/baseline_20261018/*` (frozen baseline witness) | 4 |
| `rfg_enum` modules in the closure | 37, all already `module` |
| LNF files with legacy headers | 1,799 |
| LNF files with `module` headers | 3 (the witness `Audit`, `AuditPart01`, `AuditPart02`) |
| `module` files blocked by legacy imports | 2 (the witness audit parts, which `import LNF`) |
| Dependency depth | 519 levels (max depth 518), at most 29 modules per level |
| Files over 9,000 lines | none (largest: `AuditPart01`, 6,502) |

The 37 `rfg_enum` dependencies are already modules, and a legacy file may
import module files. The migration is therefore entirely within `lnf/formal`
and does not touch `rfg_enum`.

The baseline witness under `witnesses/` is frozen evidence for its old layout.
Its split was given `module` headers, so `verify_serial.py`'s full route, which
compiles every `.lean` file outside `.lake`, will fail on its two parts.
W1 resolved (2026-11-14, closure handoff batch 1): the frozen witness is
excluded from the active closure by name (`audit_layout.FROZEN_WITNESSES`;
`check.py`'s `dependency_sources` skips it), and its bytes are left untouched.
Instead of being compiled it is checked separately: `frozen_witness_roots()`
verifies both parts against the witness receipt (hashes, selector count,
ordered digest), and `check.py` and `tools/test_audit_layout.py` require every
one of its 9,974 selectors to remain an active audit selector. Its historical
report is not relabelled and makes no claim about the active build.

## Visibility rules to apply per file

A correct migration preserves every downstream proof without exporting more
than needed.

1. **Imports.** Re-export with `public import` exactly the modules whose
   declarations appear in this file's *public statements* (theorem and def
   types, structure fields). Imports needed only inside proofs become plain
   `import`. Use `import all` only where a file must read another file's
   private declarations or unexposed bodies. Same-package uses must be
   justified and listed.
2. **Declarations.** Theorems, defs and structures that are proof roots,
   audit selectors or `AuditAliases` targets, or that downstream files use,
   must be `public`. Helpers used only locally become `private`, and that
   must be checked by building every importer.
3. **Exposure.** A def whose body downstream files unfold (`unfold`,
   `simp [f]`, `rw [f]`, `decide`, `rfl`, `show`, definitional `omega` atoms,
   pattern-matching equations) needs `@[expose]`. Find these with the
   importer builds, not by guessing. Theorem proofs are never exposed.
   Instances, `abbrev`s and `@[reducible]` defs used for typeclass inference
   or `decide` must be checked explicitly.
4. **Unchanged statements.** No statement, name, namespace, universe or
   implicit-argument change; no new `axiom`, `sorry`, `native_decide` or
   `implemented_by`. Files stay at or below 10,000 lines (target 9,000).
5. **Conservative first form, then tightening.** For each file, the first
   migrated form is the most permissive correct one: `public import` of
   every import plus `@[expose] public section`. Once the file's importers
   build, tighten it by rules 1–3. A file counts as migrated only after the
   tightening pass, with the remaining exposures listed in its row of the
   migration log. The permissive form alone is the "mechanical" migration
   this plan rejects.

## Order and batching

- Migrate in increasing dependency depth (`migration_order` in the inventory).
  A file is migrated only after **all** of its local imports are.
- Batch by depth level (at most 29 files per level). Commit each batch with
  its build log. Never mix migration commits with proof changes.
- **Leaves and mid-levels** build locally, one at a time, with
  `tools/memory_exec.py` + `verify_serial.py --target <module>`. The guarded
  runner limits are never raised.
- **The root `LNF`, `AuditAliases`, both audit parts and the full
  `check.py` route** run under the guarded runner (see below). If they exceed
  local limits, they move to `.78`/`.111` or GitHub CI. Only the user
  authorizes that, and no server or CI job is started by this plan.
- The audit files (`AuditAliases`, `AuditPart01`/`02`, `Audit`) migrate last,
  after the root. Every one of the 12,340 ordered selectors and 200 aliases
  must stay byte-identical. `AUDIT_SPLIT.json` gets a new receipt, while the
  preserved `AUDIT_SPLIT_ORIGINAL.json` and older receipts stay unchanged.

## Evidence required before the migration counts as done

1. **Fresh build** of every module in the closure under v4.35.0-rc3 through
   the guarded route: `verify_serial.py` full route or its server/CI
   equivalent, with a new `verification_route.json`.
2. **Complete axiom audit:** both audit parts executed (`tools/run_audit_parts.py`
   or the checker route). All 12,340 selectors plus any added since must be
   present exactly once, with only propext/Classical.choice/Quot.sound.
3. **Statement preservation:** a fingerprint of every audited root's type and
   every exported declaration's signature, taken from the legacy build
   *before* the migration, must equal the fingerprint after it. Add a small
   read-only fingerprint tool as step 0.
4. `inventory.py --check` and `tools/test_audit_layout.py` pass; the
   10,000-line CI check passes; `module_inventory.py` reports 0 legacy LNF
   files and 0 blocked module files.
5. **A migration receipt** listing per-file source hashes before and after,
   the exposure list, and links to the logs. Old verification receipts are
   not relabelled as covering the migrated sources.

Only after 1–5 pass may the `AGENTS.md` exception be withdrawn. Palomar or
publication readiness is a separate claim after that: Palomar's Challenge also
has its own 1,000-line / 100-KiB cap.

## Steps

| Step | Work | Where |
|---|---|---|
| M0 | Statement-fingerprint tool + baseline from the current legacy build | local, read-only |
| M1 | Decide W1 (baseline witness): done 2026-11-14, excluded from the closure and receipt-checked | local |
| M2 | Migrate depth levels 0–~50 (foundations: `LNF.Jungle`, `Reachability`, `DFS`, `Worklist`, `Native*`/`Python*` leaves) | local, per module |
| M3 | Migrate `LNF.Reducible.*` by level (1,600 files) | local, per module; long |
| M4 | Migrate `LNF.Irreducible.*` and the remaining top-level modules | local, per module |
| M5 | Root `LNF`, then `AuditAliases`, `AuditPart01/02`, `Audit` | guarded runner; server/CI only with user approval |
| M6 | Evidence 1–5, migration receipt, withdraw the exception | local + user-run full route |

Proof rounds (`ROUND_PLAN.md`) continue in parallel under the legacy exception.
New proof modules written before M3/M4 reach them are migrated in their level
like any other file.
