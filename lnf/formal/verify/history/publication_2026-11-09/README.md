# LNF publication cleanup and audit-header repair, 2026-11-09

## 1. Privacy cleanup

Commits `18b6525d28` (untrack and preserve) and `760eed8f48` (artifact rebuild).

- [Before](private_manuscripts_before.json): the unchanged repository guard
  (`rfg_enum/formal/scripts/check_private_manuscripts.py`, script SHA-256
  `854295c5…0866`) reported six LNF findings at `cf6e5f7140`.
- [After](private_manuscripts.json): zero findings at `760eed8f48`. The
  guard's `--enforce` gate also exits 0. The script is unchanged.
- [Preservation](manuscript_preservation.json): exact paths, sizes, Git blobs
  and SHA-256s for the six assets. All six were checked byte-identical to the
  committed blobs before untracking.
  - The three reducible-paper editions are three distinct versions. They are
    copied to the ignored `lnf_paper/private_history/<original path>` tree,
    and their tracked originals are removed.
  - The three dom TeX table fragments are untracked in place. The local files
    are kept and are now ignored.
- `.gitignore`:
  - The three table exceptions are removed; the two raw-measurement CSV
    exceptions remain.
  - New rules keep `.tex/.bib/.bbl/.pdf/.doc/.docx/.odt` out of `lnf/formal/`.
- Active lookups updated:
  - `lnf/make_dom_artifact.py` no longer packages the fragments and now refuses
    any paper asset in its manifest.
  - The generator `lnf/dom_results_tables.py` (docstring only) and the CSVs
    remain public.
  - `server_grind/integrate.py` now preserves future original editions in the
    private tree.
  - The `corrected/deletion_common_policy_v1/README.md` note points to the
    private copy.
- Frozen records keep their original paths and hashes. These are
  `CORRECTIONS.json`, `claims.json` notes, old verification reports and
  history.
- Archives:
  - `artifacts/dyndom_artifact.zip` contained the three fragments. It was
    rebuilt: it lost those three members, and the only other members that
    changed are `README.md`, `MANIFEST.sha256` and the generator's docstring
    edit.
  - `dynlnf_red_artifact.zip` (1,554 members) and
    `dynlnf_irred_artifact.zip` (1,562 members) contain no manuscript-format
    member, including nested archives.
  - The red/irred packager already rejects paper assets.

The guard checks committed paths at one revision. Earlier Git history is not
rewritten and still contains the old blobs.

## 2. Audit-split header repair

- Lean `v4.35.0-rc3` rejects a `module` file that imports the legacy LNF
  library. All four split files therefore use legacy headers, under the
  temporary exception in the repository `AGENTS.md`:
  - `LNF/Audit.lean`;
  - `LNF/AuditAliases.lean`;
  - `LNF/AuditPart01.lean`;
  - `LNF/AuditPart02.lean`.
- All 12,340 ordered selectors (digest unchanged) and all 200 aliases (digest
  unchanged) are byte-identical.
- `LNF/AUDIT_SPLIT_ORIGINAL.json` is the untouched original receipt.
  `LNF/AUDIT_SPLIT.json` carries the new part, alias and wrapper hashes, plus a
  `header_repair` record.
- `audit_layout.py` now expects the legacy part header. `tests/test_audit_layout`
  passes, and `inventory.py --check` passes.

**Fresh verification did not complete; `compiled_after_split` stays `false`.**

- The guarded attempt was `verify_serial.py --target LNF.AuditAliases`, to be
  followed by `tools/run_audit_parts.py`.
- It compiled every dependency, but failed at the root `LNF`:
  `failed to read file …/SourceRebuildParentPostProgress.olean`. The file is
  present and validly cached.
- The guard's peak committed memory was 1,250,037,760 bytes, at the
  1,250,000,000-byte commit limit, while importing 611 MB of LNF `.olean`
  files ([memory receipt](audit_compile_memory.json)).
- This is a resource-limit failure. It was not bypassed, and the limits were
  not raised.
- The audit parts were not executed. Executing them needs a user-authorized
  run on `.78`/`.111` or in GitHub CI. None was started.

The frozen witness split `witnesses/baseline_20261018/` still has `module`
headers. `verify_serial.py`'s full route compiles it and would fail there too;
see W1 in `MODULE_MIGRATION_PLAN.md`.

## 3. Module migration

The plan is in `MODULE_MIGRATION_PLAN.md`, and the inventory in
`MODULE_MIGRATION_INVENTORY.json` (`tools/module_inventory.py`). No file was
migrated. No publication or Palomar readiness is claimed.
