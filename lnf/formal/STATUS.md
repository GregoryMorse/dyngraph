# LNF formalization status

## Current (2026-11-14, U3 full audit passed; module migration passed)

All local closure rounds (L01-L21, M01-M17) are done (`python tools/round_state.py status`).
Ledger, from `claims.json`, with `inventory.py --check --require-complete all` passing:

| Paper | Verified | Evidence checked | Out of scope | Open/partial | Rows |
| --- | ---: | ---: | ---: | ---: | ---: |
| Reducible | 66 | 7 | 3 | 0 | 76 |
| Irreducible | 101 | 8 | 2 | 0 | 111 |

- Audit: 13,641 single-name selectors in `LNF/AuditPart01-02.lean` (receipt
  `LNF/AUDIT_SPLIT.json`). Every local theorem is covered, found by section/namespace-aware
  discovery with alias resolution. The frozen 2026-10-18 witness is excluded from the closure
  and receipt-checked; all 9,974 of its selectors remain active.
- M17 proof links: `inc_update_structural` and `dec_update_structural` (unconditional, with
  `R_s = n(m+m')+1`), and `dfs_insert_driver` and `dfs_delete_driver` (DFS backend output to
  `NConf` to driver, with the certificates derived rather than assumed). They were compiled and
  axiom-audited module-wise under the guarded runner (v4.35.0-rc3).
- Manuscripts: FIXES I1-I26 and R1-R7 are applied where they need text, and both PDFs rebuild
  clean. Artifact: every transcript the papers cite is packaged.

**Full verification passed.** The user-authorized U3 run on `.78` freshly compiled all
1,952 targets (including root `LNF` and `AuditAliases`), executed both audit parts and passed
the unchanged checker with `--require-complete all`: **1,955 Lean sources / 13,641 audited
roots**, both paper gates true under Lean 4.35.0-rc3. The fresh receipt matches the committed
`56f84426d6` source, claims and paper hashes, and was independently matched to the live local
inputs before integration. `compiled_after_split` is now true, backed by that receipt.
Peak server RAM was 2,311,528,448 bytes with no memory-limit/OOM events. Canonical red/irred
artifact ZIPs were rebuilt from the clean committed checkout and passed manifest and extracted
smoke checks. See `verify/reviews/U3_CLOSURE_20261114.md` for scope and retained evidence.

**Module migration passed (2026-11-14).** All 1,918 LNF files moved to the Lean module
system, with no statement, proof or name changes (`verify/reviews/migration/MIGRATION_LOG.md`).

- **Signatures:** all 26,447 public signatures and all 13,641 audit selectors match the
  legacy build.
- **Full route:** the guarded route ran once on `.78` on the migrated sources of
  `f35f0eeac3`, from scratch with no cached modules: 1,955 sources / 13,641 roots, both
  paper gates true, peak 1.54 GB, no memory events.
- **Axioms:** no root gains an axiom. Ten `LNF.Irreducible` roots no longer use
  `Classical.choice`. A trace shows why: in module mode, `simp` picked a different
  `EquivBEq Nat` instance.
- **Receipts:** `verify/reports/verification_report.json` is the new receipt, and
  `tools/verification_receipt.py` reports it fresh. The U3 receipt above covers the legacy
  hashes only and is kept as history.

**Not yet established.**
- Publication and Palomar readiness: a separate claim, which is not made here. Palomar's
  Challenge also has its own 1,000-line / 100-KiB cap.

**Server retired (2026-11-28).** At the user's request, the old `lnf` tmux session,
exclusive Codex/controller scope, four LNF workspace trees and owned launcher on `.78`
were removed. Final checks on `.78` and `.111` found no LNF workspaces, temporary paths,
processes, units, cron entries or tmux session. The unrelated `osr` session was preserved.
All 1,955 local proof-source hashes, migration evidence and the recovered final checkpoint
were validated before deletion; these remain local. No Lean build, source/checkpoint pull,
research resume or automatic retrieval was started. The STOP marker and disabled watcher
remain. See `server_grind/checkins/20261128_cleanup.json`. The October merge record below
is kept as history.

## History: merge check-in 2026-10-22

### LNF formalization status

Manual merge check-in **2026-10-22**. Server checkpoint **a47c89511919** is merged
with the local Sonnet development against common base33e0a65532f4. The independent
full merged audit passed under **Lean4.35.0-rc3**, compiler470d5ce1400764999581fd26d5d72b00d990b0f4:
**1686 Lean sources /10902 audited roots**,88 compiled and1597 exact cache hits.
All10159 latest server roots and9974 prior local audited roots retain their exact
axiom sets. No original checker/resource constraint was weakened;334 frozen controls
passed. Verification sources were read-only with network disabled in the existing
7.5GB/zero-swap scope. No OOM or OOM kill occurred. No local full rebuild ran.

| Paper | Verified | Partial | Review | Open | Unfinished | Complete |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Reducible |21|32|8|15|55|No|
| Irreducible |43|25|2|41|68|No|

Both original completion gates still fail:123 whole obligations remain. This
merge preserves Sonnet's42 additional verified irreducible rows and all its
partial progress; it does not promote paper rows merely from audit/root growth.

All independent source files survive. Five shared files were merged explicitly:
imports, audit registrations, progress, reducible ledger and claims.json. The
snapshot row's roots were combined and both residual histories retained; generated
ledgers were regenerated. Two global-name collisions required identifier-only
substitutions in3 local files; exact originals and both results are preserved.
Audit-only aliases cover full primed/Unicode names and section scopes while the
frozen checker remains unchanged. These aliases are not mathematical progress.

Server progress includes native UF caller/dispatch/counter/restore dependencies.
Sonnet's local UF completeRestore, conditional D1 framework, irreducible collapse,
identities/localization, Phase1-4, non-vacuity repair and cost work are retained.
Scope qualifications and original counterexamples remain. The UF correction is
still prepared/unapplied; whole caller/legal-history/backend/totality/cost work remains.

The newer paused server snapshot **c6b1c764148e** is fully recovered separately.
Its70 Lean source deltas and metadata/logs are archived outside compiled sources.
Its full audit failed at a duplicated dfsReferences declaration; the last3 receiver
modules only have focused-build success. They are not part of this verified merge.

Final read-only observation confirms **Goal paused**, no active Lean jobs,
unchanged server repository/export and no surviving transient audit service.
Automatic retrieval remains disabled and the local STOP marker is preserved.
No proof-development/model job or resume was started. A safety Git branch and
hash-verified pre-merge backup protect the local starting state.

See MERGE_20261022_REVIEW.md, PROGRESS.md, verification_report.json and
server_grind/checkins/20261022_merge.json. Original local/server handoffs, exact
name mappings and full validation evidence are under witnesses/merge_20261022/.
