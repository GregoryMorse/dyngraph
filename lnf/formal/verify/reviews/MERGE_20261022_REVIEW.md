# Three-way LNF merge review — 2026-10-22

Inputs: common audited33e0a65532f4; server auditeda47c89511919; local Sonnet
state protected by backup/lnf-before-merge-20261022T203312Z and a byte-hashed backup.
The active tree was not used as a replacement target until independent validation.

Five file conflicts: LNF.lean and LNF/Audit.lean preserve both import/root sets;
claims.json is merged by claim ID and field, preserving local statuses/reviews,
combining snapshot_binding roots and retaining both residual histories;
REDUCIBLE_LEDGER.md is regenerated; PROGRESS.md has both exact prior handoffs
archived and a concise current frontier. Every independent proof file is kept.

Two declaration collisions cross branches. The already audited names keep their
meanings; the local alternatives become sourceUfReject_restoreHelper_graphFrame_registered
and LNF.jungle_white_path_reach. One local caller reference changes accordingly.
The3 before-files are archived verbatim. name_repairs.json gives exact hashes
and claim-root additions. No hypothesis, conclusion or proof strategy is changed.
The full audit compiled the repaired modules successfully.

The frozen auditor's public-name lexer is ASCII-only and does not track sections.
Audit.lean adds regular Lean abbreviations of exact existing proof terms to cover
those names, plus all missing support/claimed roots. Full-name coverage and
original-registration mappings are in audit_coverage.json. No earlier audited
declaration is shadowed. No checker or resource limit is edited. The original
merged audit text is preserved as original_merged_Audit.lean.md.

Independent audit:1686 sources,10902 roots,88 compiled,1597 exact cache hits;
all10159 server roots/axioms and9974 prior local audited roots/axioms preserved.
Original check.py admission/root/axiom/inventory checks and334 frozen controls
passed. Compilation reused only exact identities and SHA-checked physical copies
of artifacts; no old artifacts or active source workspaces were modified.
The isolated audit ran read-only with networking disabled in the existing7.5GB
scope, while the native Goal remained paused. Both whole-paper gates remain false.
Logs, root evidence, adapter/thread metadata and memory statistics are in validation/.

All later server WIP is recovered in the local immutable checkpoint store. Its70
changed/new Lean sources, registrations, handoff, generator and relevant logs are
also preserved under witnesses/server_paused_20261022/. That WIP's full audit has
an import collision between SourceUfHelperReferences and SourceUfForeignHelperReferences;
the final3 receiver modules have focused success only. No unverified WIP is
silently promoted into this merged audit.

Current ledger: reducible21 verified/55 unfinished; irreducible43 verified/68
unfinished. Local statuses/reviews and every claimed root survive. Every paper
scope/counterexample/prepared correction remains explicit. Read PROGRESS.md for
the two continuation fronts. Preserve the NJungle/NConf non-vacuity repair.

The verified report now certifies this combined tree, not the server tree alone.
Future pulls must use another three-way merge if either side advances. Never
copy a server claims.json, Audit.lean or verification_report.json over this branch
or weaken exact-snapshot import checks to force a match. Checkpoints are fetched
only upon explicit request; no watcher or background retrieval is authorized.
The server Goal stays paused until the user explicitly resumes it.
