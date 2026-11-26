# User requirements

- Repository-wide source-size rule (2026-11-03): every Lean source, including
  audits, generated declarations, witnesses and unused modules, must stay at
  or below 10,000 physical lines. Aim below 9,000 to leave development room.
  Split at declaration/section boundaries; do not minify statements, omit
  audit roots, weaken claims or silently relabel old verification evidence.
  Palomar's independent Challenge has the separate 1,000-line / 100-KiB cap.
  New Lean files must also use the Lean module header and proper public
  interfaces. Existing legacy-module migration is a separate checked change;
  do not bulk-add headers and claim old verification receipts still apply.
- LNF legacy-header exception (2026-11-09) withdrawn on 2026-11-14: the checked
  LNF module-system migration passed (all 1,918 LNF files are modules; evidence
  in `lnf/formal/verify/reviews/migration/`, including a fresh full guarded
  route on the migrated sources). New LNF Lean files must use the module header
  like all others. The legacy U3 receipt stays history for the legacy hashes.
  Publication or Palomar readiness for LNF is a separate claim, not implied by
  the migration.
- TeX, bibliography, paper-only tables, figures and images belong in the
  existing paper folders. Their generators belong with code. Do not physically
  relocate paper assets merely to exclude manuscripts from public artifacts.
- The user authorizes retrieval of needed verification reports from `.78`
  (2026-11-03). Do not repeatedly ask for report-only retrieval. This does not
  authorize automatic checkpoint/source pulls, build-cache downloads or
  resuming paused research agents.

- Checkpoint retrieval is manual: fetch only when the user explicitly requests it in the active turn. Do not run, install, schedule or restore local background checkpoint watchers, scrapers, polling loops or automatic pulls. A status, restart or cleanup request does not authorize a fetch. Preserve the LNF STOP marker and disabled watcher entry point. Previously authorized server-side checkpoint creation after agent turns is separate from retrieval to this computer.

- BFS-specific authorization on 2026-10-24: the user permits BFS audits on `157.181.172.111` and retrieval of their results without asking again. This supersedes the per-turn explicit-fetch requirement for those BFS audit results only; it does not authorize LNF retrieval/resumption or checkpoint watchers. Existing server resource limits remain in force.

- Prefer to keep routine local work below 2 GB of RAM, including child processes, so this computer does not thrash. The user clarified on 2026-10-10 that this is a convenience preference, not a proof-completion criterion or a GitHub CI limit. Run only one local verification job at a time; use the existing guarded runner and move intensive verification to the authorized servers or final GitHub CI rather than spending proof rounds tuning local memory.
- For local Lean verification, use `lnf/formal/tools/memory_exec.py`, which enforces process-tree quotas and a shared memory-budget mutex. Do not bypass resource-limit failures.
- The user separately authorizes intensive jobs on the confirmed SSH servers `157.181.172.111` and `157.181.172.78` with at most 8 GB of aggregate RAM and multiple cores. The user withdrew `.79`; the earlier enum-paper verifier there was stopped after 60 checked modules, its sources and artifacts were recovered locally and transferred to `.78` with verified hashes, and only that owned `.79` workspace was removed. Do not run further research on `.79`. Use an isolated folder, enforce a process-tree memory limit, and fetch progressed sources, logs and evidence only on explicit user request. Keep intensive work off this local computer.
- The LNF formalization must use `leanprover/lean4:v4.35.0-rc3`. Reverify under that toolchain before reporting proofs as current.
- See `lnf/formal/AGENTS.md` for the verified limits and runner usage.

- Scoped exception explicitly authorized on 2026-10-10: the OEIS b-file
  generation task may use at most 32 GB aggregate RAM on `.78` across all
  related jobs, with hard cgroup caps, no swap, current-usage checks before
  launch, bounded wall time, and frequent retrieval of saved terms. The local
  cap for this task remains a hard 2 GB. This does not raise the separate Lean
  proof-session cap or authorize research on `.79`/`.80`. See
  `rfg_enum/BFILE_GENERATION.txt` for the generation and checkpoint policy.

## Enumeration project location

- The single current enumeration Lean project is `rfg_enum/formal`. The old
  `enum_paper/formal` working tree and separate `dyngraph-enumeration` workspace
  are retired; do not recreate or treat either as an active source of truth.
- Preserve verified proof-source bytes and certificate receipts. Historical
  `enum_paper/formal/...` keys inside frozen manifests identify review inputs,
  not live paths; do not bulk-rewrite those keys or their hashes.
- Enumeration manuscripts remain local in ignored `enum_paper/`. Code
  supplements must not contain manuscript sources, PDFs, or build caches.
