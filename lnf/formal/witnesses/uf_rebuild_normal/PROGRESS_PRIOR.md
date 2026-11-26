# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn269; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.

Closed: sourceUfRebuild_counterSuffixStorage preserves caller DFS/graph storage and private receiver ownership through actual native Counter/get/list allocations and loopcounts/work/last_size/rebuilds writes. sourceUfRebuild_counterSuffixFieldFrame derives preservation of every receiver field outside those four written names, from ordinary BEFORE live storage and actual suffix.

Exact domain: Ordinary BEFORE CallerGraphStorage/private owner for storage; BEFORE StorageLive for field frame. Actual looptype values read, native integer-frequency Counter allocation, get/default/list, succ key/set-length sum/max, rebuild counter read/increment/write. No desired AFTER state/storage/reads/frame/ownership/domain or SourceOuterMemory. Counter/library import realization and native history key-order invariants remain explicit gaps; this proves native logical semantics, not physical library implementation.

Acceptance met for native counter suffix storage/field frames; full chronological composition and library realization remain open. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. Lean4.35.0-rc3 passed: one new module, all logs/SHA and exact cache counts retained. Two Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit; no whole row promotion.

Controller boundary 1abc586f2071 verified 1524 sources/10022 roots. Queue refreshed from its hash-matching audited ledger.

Residual and exact next lemma/tactic: R01/D3/snapshot_binding partial. Next sourceUfRebuild_normalStorage: compose SAME chronological DFS, sweep/unpack/assignments and counter suffix; use field frames to retain six DFS/loop result refs, then bind actual initializer/rebuild callers. Other rejection paths, chronological fixed-vertex histories, current jungle/clock/semantic-node correspondence and semantic loop correctness remain. Native Counter/library realization and valid dictionary histories explicit. Recursive gate pending preserved256MiB failure; finite leaf cannot discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.
