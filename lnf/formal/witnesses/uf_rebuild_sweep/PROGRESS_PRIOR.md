# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn267; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.

Closed: sourceUfSweep_returnMemory composes actual successful traversal and actual lp/loopParent/looptype tuple allocation, deriving private memory and original parents/types/lp/forest/tuple freshness. sourceUfSweep_returnTuple derives exact tuple contents and native private role. sourceUfSweep_returnCallerStorage transports all ordinary BEFORE caller DFS/graph storage through SAME complete normal sweep.

Exact domain: Ordinary BEFORE StorageLive for return memory; actual normal traversal then native tuple allocation. Caller corollary uses BEFORE CallerGraphStorage and SAME run. Exact tuple follows allocation alone. No desired AFTER storage, contents, frame, ownership, domain or SourceOuterMemory. Only normal path returns; ValueError paths remain modeled by prior traversal roots. Semantic LNF correctness and totality are not conclusions.

Acceptance met for actual normal return tuple/private closure/caller storage; rebuild receiver assignments remain open. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. Lean4.35.0-rc3 passed: one new module, all logs/SHA and exact cache counts retained. Three Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit; no whole row promotion.

Controller boundary df0e6c20faf7 verified 1522 sources/10016 roots. Queue refreshed from its hash-matching audited ledger.

Residual and exact next lemma/tactic: R01/D3/snapshot_binding partial. Next sourceUfRebuild_sweepResultFields: bind actual evaluated sweep arguments, SAME normal return, exact tuple unpack and three lp/loopParent/looptype receiver assignments, derive result fields and storage frames. Then actual Counter/loopcounts/work/last_size/rebuilds suffix. Chronological fixed-vertex caller histories, other rejection paths, jungle/clock/semantic-node correspondence and semantic loop correctness remain. Recursive gate pending preserved256MiB failure; finite leaf cannot discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.
