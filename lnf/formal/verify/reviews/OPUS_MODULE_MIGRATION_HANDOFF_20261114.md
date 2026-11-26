# Opus: checked LNF module migration

**Completed, 2026-11-14.** The instructions below are historical. All 1,918
active LNF modules were migrated, signatures and selectors were preserved, and
the full guarded route passed on the migrated sources. See
`migration/MIGRATION_LOG.md` and `migration/MIGRATION_RECEIPT.json`.
Do not restart migration. Publication and Palomar readiness are separate claims.

U3 **passed**: 1,955 Lean sources, 13,641 audited roots, both paper gates true.
Read `U3_CLOSURE_20261114.md`, current `STATUS.md`, and
`../../MODULE_MIGRATION_PLAN.md`. Preserve the combined local work; do not reset
to a server branch. No mathematical obligation is currently open.

The remaining publication requirement is the checked module migration:

1. Refresh the migration inventory; its November 9 counts predate closure.
   Capture normalized type/signature fingerprints of every audited root and
   exported declaration **from the successful legacy build before any header
   changes**. The retained `.78` U3 workspace contains its exact sources and
   compiled baseline. Read-only extraction is a bounded verification job, not
   a resume of the paused research Goal.
2. Follow M2-M5 bottom-up. Preserve proof bodies, statements, names, universes
   and implicit arguments. Apply the conservative first form, then tighten
   public imports, declarations and exposed bodies, recording downstream uses.
   A bulk header edit alone does not complete migration.
3. Keep every Lean file below 10,000 lines, preferably 9,000. Preserve selectors,
   aliases and frozen witness bytes. No admissions, new axioms, `native_decide`,
   weakened checker or omitted roots.
4. Build changed modules and affected importers through the existing guard,
   one job at a time. Reuse exact caches; avoid repeated unchanged-target checks.
   Move intensive checks to authorized `.78`/`.111` within existing aggregate
   limits rather than raising local limits.
5. Commit coherent migration batches separately from proof changes, preserving
   concurrent BFS/DOM work. Finally compare every signature against the legacy
   baseline, run the full guarded build/axiom/completion route once and retain
   a new receipt for migrated hashes. Keep this legacy receipt as history.
6. Complete M6's source-hash/exposure/log receipt before withdrawing the legacy
   exception. Publication/Palomar readiness is separate, including the separate
   Challenge cap.

Keep the server research Goal paused. No automatic checkpoint pulls, watchers
or scrapers; source/checkpoint retrieval requires an explicit request. Needed
verification reports retain their standing retrieval authorization. Keep paper
assets in `lnf_paper/`. Current artifact ZIPs are validated outputs of
`56f84426d6`; rebuild only when their packaged inputs change.
