# BFS publication cleanup, 2026-11-08

The committed BFS publication tree has no remaining manuscript-path findings.
The seven current ZIPs contain no manuscript-format members, including nested
archives. Manuscripts, revisions, the original arXiv HTML/TAR, the revision
patch and paper-only tables are preserved under ignored `bfs_paper/`.

The repairs are in `65d6d8edbe68d23aa011f470666ecf179de33896` and
`04bbcf41eb05a33318ef9cc85d797166ab27527d`. The latter is the checked source
commit for these publication receipts; the following commit only adds reports.
Its committed `bfs/` contents total 127,620,322 bytes, excluding Git history,
ignored runtime records and private papers. `bfs_paper/` has zero tracked files.
Use the inventory command below to measure the final report-bearing commit.

## Preservation and privacy

- [Before](private_manuscripts_before.json): 22 BFS findings and six LNF findings
  from the unchanged repository manuscript guard.
- [After](private_manuscripts.json): zero BFS findings; the same six LNF
  findings remain. The global guard consequently still fails its enforce gate.
- [Preservation](manuscript_preservation.json): exact paths, sizes and SHA-256s
  for 25 private assets. Twenty legacy formal-folder assets were moved into
  `bfs_paper/private_history/`; five existing paper-folder tables were untracked
  and remain in place. All private bytes were rechecked after the local audit.
- The five conflicting ignore exceptions and the supplement packager's paper
  table entries were removed. The local ledger audit reads actual private
  manuscript bytes at their new locations and still verifies the original
  hashes. It writes its manuscript patch into the private folder.

No manuscript data was put into a new public recovery archive. The old Git
history, recovery tag, frozen index and old verification receipts remain
unchanged. They retain earlier papers and review bundles, so exporting the
entire repository history is outside this current-tree publication check.
Do not restore those paper bundles into public artifacts.

## Lean source-size check

[Publication inventory](publication_inventory.json) checks all 8,736 physical
BFS Lean files, including audits, generated files and unused modules, plus all
committed Lean files and current ZIP/TAR members: 14,466 committed file/member
occurrences in total. None exceeds 10,000 physical lines.

The largest source including archive members is
`completion_2026-10-11/R11_public_component_1020/results.zip!source/PublicTypes.lean`:
**2,713 lines**. The largest loose file is
`completion_2026-10-11/R11_module_migration_733_full/retrieved/source/WordHashInteriorEraseCost.lean`:
**655 lines**. No splitting or proof editing was required.

Every physical Lean file matches the frozen inventory, whose unchanged SHA-256
is `df0bb17962248a18517f5175a1bc11c6fc8f8a016d50d55333e7843dfa0a2373`.
Every committed loose Lean file also matches its physical bytes. No imports,
statements, audit roots, source pins or old passes were relabelled.

## Fresh verification

- All ten evidence-recovery tests passed.
- [Checker controls](checker_controls.json) accept a synthetic clean tree and
  reject a tracked paper, a nested manuscript archive, a generated 10,001-line
  Lean member and a private table in the packaging manifest. The temporary
  fixture was removed.
- [Accepted-component recheck](accepted_component_recheck.json) reconciles the
  1,135 dependency modules and eight component modules, source hashes, theorem
  types and permitted axioms for all 1,566 statements at accepted pin 1020.
- [Ledger recheck](ledger_recheck.json) passes the existing source-pin and
  bookkeeping checks for all 112 claims and 20 rounds using the preserved
  private manuscript inputs.
- [Verification summary](verification.json) and the five `*_memory.json`
  receipts record fresh cleanup checks under the existing guarded process-tree
  and memory limits. No concurrent local verification, remote job or CI
  dispatch was used.

These are fresh source/type/axiom-evidence and publication checks, **not a new
Lean kernel replay**. There are zero changed Lean inputs and zero affected
dependency closures to rebuild. Old kernel evidence remains evidence for its
original frozen inputs. Neither entire paper is claimed to be verified.

## Reproduction

From the repository root, with the existing private inputs available for the
local manuscript/ledger audit:

```powershell
python rfg_enum/formal/scripts/check_private_manuscripts.py --root . --revision HEAD --output tmp/bfs-private-manuscripts.json
python lnf/formal/tools/memory_exec.py --stats tmp/bfs-publication-memory.json -- python bfs/formal/check_publication.py --revision HEAD --output tmp/bfs-publication.json
python lnf/formal/tools/memory_exec.py --stats tmp/bfs-ledger-memory.json -- python bfs/formal/completion_2026-10-11/verify_plan.py
```

The first command's `--enforce` option still returns failure for the six LNF
findings. No enum, LNF or SCCReach source was changed. No history was rewritten
and nothing was pushed. This is not a whole-monorepo readiness claim. The
archive scan checks member names and Lean lines; it does not certify arbitrary
embedded text or image purpose.
