# LNF proof progress

## Current (2026-11-14)

The closure handoff (`verify/reviews/OPUS_CLOSURE_HANDOFF_20261113.md`) is complete through
round M17: audit plumbing, the A3/A4 proof links, the manuscript and artifact delivery, and the
ledgers. See `STATUS.md` for counts and `ROUND_PLAN.md` M17 for detail.

The user-authorized U3 full audit passed on `.78`: 1,955 Lean sources, 13,641 audited roots,
both paper completion gates true. All compilation targets were rebuilt under Lean 4.35.0-rc3;
the fresh receipt matches the committed and live source/claim/manuscript hashes. Both artifact
ZIPs are rebuilt and validated. See `verify/reviews/U3_CLOSURE_20261114.md`.

The checked module migration (`verify/reviews/OPUS_MODULE_MIGRATION_HANDOFF_20261114.md`)
is done.

- **Scope:** all 1,918 LNF files are modules. Statements, proofs and names are unchanged.
- **Evidence:** the signatures match the legacy fingerprints. A full guarded route on the
  migrated sources passed: 1,955 sources / 13,641 roots, both gates true. See
  `verify/reviews/migration/MIGRATION_LOG.md`.
- **New files:** new LNF files use the module header.
- **Remaining:** publication and Palomar readiness, a separate claim.

The server research Goal stays paused, and no automatic checkpoint retrieval was enabled.

## History

### Current merged proof state — 2026-10-22

Server Goal remains manually PAUSED for budget. No resume/input sent; no automatic retrieval.

2026-10-23 local steering: follow the active section of `LOCAL_HANDOFF.md`.
Continue reducible first, including the shared dynamic DFS correctness and
recursive-to-iterative proofs now; exhaustive UF rollback completion is not a
prerequisite for that independent work. Correct the archived D1 note's reversed
ancestry wording: `isAncestor(u,t)` means t is an ancestor of u. Reuse the existing
source helper proof. Next deliverable: an insertion-program invariant and its
first preservation theorem. Keep genuine counterexamples scoped to their claims.

Merged audited servera47c89511919 with the local Sonnet branch using common base33e0a65532f4.
Independent full Lean4.35.0-rc3 audit PASS:1686 sources/10902 roots;88 compiled,
1597 exact cache hits. All10159 server and9974 previous local audited roots/axioms
preserved. Original checker, admission, inventory and334 frozen controls passed.
Local statuses/reviews and proof roots preserved. Whole gates remain false:
reducible21 verified/55 unfinished; irreducible43 verified/68 unfinished.

Name-only collision repairs preserve both proofs: Sonnet's helper result is
sourceUfReject_restoreHelper_graphFrame_registered, its reach-form white-path
result is LNF.jungle_white_path_reach. Only3 local files have identifier substitutions;
exact originals and all alias/registration mappings are archived. Other proof leaves
remain byte-identical. See MERGE_20261022_REVIEW.md.

Local continuation retained: fixed-vertex UF sourceUfReject_completeRestore;
DfsFramework's conditional D1 framework; irreducible marking collapse, record/body,
localization, collectors, Phase1-4, non-vacuity repair and charged closure/cost proofs.
Original source handoffs are witnesses/merge_20261022/local_PROGRESS.md and server_PROGRESS.md.

Later server WIPc6b1c764148e is recovered separately:70 changed/new Lean sources
archived as documentation. Its full audit failed because SourceUfHelperReferences
and SourceUfForeignHelperReferences duplicate sourceUfInsertionRestore_dfsReferences.
The final3 receiver modules passed a focused build but remain WIP.

On explicit continuation: resolve that duplicate without deleting either result;
register/bind the receiver batch and compose actual dispatch/native rebuild domains.
Reuse local completeRestore; derive forestComplete and the whole-client LNF restore
join. D1/D2 need the actual hybrid programs to establish FrameworkFacts; recursive
source binding remains pending its preserved256MiB failure. Continue reducible
closure first; preserve the43 irreducible verified rows and advance their remaining
source/program/cost bridges. NJungle/NConf representation scope remains explicit;
do not reinstate vacuous Configuration Nat arguments. Both papers remain incomplete.
