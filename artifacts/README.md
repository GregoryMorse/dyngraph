# Code and data artifacts

The ZIPs are optional downloads, not inputs to the Lean proof build. They
remain available at the exact public Git revision recorded in
[`pinned-downloads.json`](pinned-downloads.json). To restore and verify them:

    python -B tools/restore_code_artifacts.py

Pass archive basenames to fetch only the packages you need. The script
checks each archive's original size and SHA-256. Do not hydrate these
downloads in a checkout being measured for Palomar.

The optional benchmark corpus is similarly retained at that revision
(Git tree `3216244393e31bcc6fa7a026d6349b9e5f0c0308`). In a full clone,
restore it for benchmark runs only:

    git restore --source=5007e8d378e1f98b7468afadaea5ed4fd275e000 --worktree -- cfgs

Neither action stages files or publishes a new release.

Manuscripts and bibliographies are distributed separately. Paper-only tables
remain in the paper folders; selected generated benchmark tables are included
as data, not as manuscript sources. The generators remain with their code.

`rfge_supplement_manifest.json` records archive and payload checksums. A
passing archive check proves payload integrity and excludes manuscripts,
private OEIS submission materials and referee working files; it
does not certify current algorithms, fresh Lean verification, or publication
readiness.

The enumeration slim/full and the reducible-LNF, irreducible-LNF and dominator
archives were rebuilt on 2026-11-03. The current enumeration Palomar interface
remains incomplete as a release: see
`rfg_enum/formal/PUBLICATION_INTERFACE_STATUS.txt`.

The two LNF archives were subsequently rebuilt on **2026-11-14** from clean
committed input `56f84426d6`, preserving unrelated working-tree changes.
Their manifests and extracted-package smoke checks pass; current receipts are
in `lnf/formal/verify/reviews/u3_20261114/artifacts.json`. The matching full Lean
U3 audit also passed, within its mathematical/pseudo-code scope. The subsequent
checked module migration and full route on migrated sources passed too; see
`lnf/formal/verify/reviews/migration/MIGRATION_LOG.md`. Publication readiness is
a separate assessment. The ZIPs do not certify the Python implementation or
fresh timing measurements.

The local BFS archive passes payload-hash and manuscript-exclusion checks,
but a fresh rebuild rejects the current `bfs/lex_cert.py` against the recorded
adversarial evidence. The previous archive is preserved, not replaced or
represented as a current-source-certified release. Its presence locally does
not mean that it is included in this Git snapshot.

The default archive check covers the three enumeration/dominator archives:

    python -B -m rfg_enum.probes.verify_supplement_archives

Use `--all` to check the separate BFS and LNF archives when they are available.
Private manuscripts remain locally intact. Excluding them from the current
snapshot does not purge older Git history. No public CI result or submission
is asserted here.
