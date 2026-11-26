# Current proof state — 2026-10-12

Goal active/incomplete; R01 turn114; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Actual Tree constructor yields the partial native child-list view, Python None parent dictionary, child/parent consistency and duplicate-free lists. Actual fresh-node allocation/row writes/root append preserve consistency and uniqueness from BEFORE snapshot rows and absence. Four roots; no desired AFTER invariant or SourceOuterMemory premise.

Exact domain: Constructor uses actual SourceTreeConstructorRun. Fresh node uses BEFORE maintained storage, exact tree/root/pred/root_succ native reads and types, SnapshotDictionaryLists, old consistency/unique lists, missing child/parent keys and actual root row. This partial-row invariant permits not-yet-created vertices; it does not assume all vertex rows already exist.

Acceptance met for constructor base and actual fresh-node consistency/uniqueness. Focused Lean4.35.0-rc3 passed two targets first attempts, 1 compiled each/258 and 259 cache hits. Logs/SHA retained; four roots and versioned binding registered for trusted capture/controller audit. No whole-scope promotion.

Controller boundary 1e9e6da8462a verified 1235 sources/9335 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma/tactic: Next sourceTreeAddEdge_data: derive partial snapshot row transforms through actual virtual append or root removal/source append/parent write, using snapshotChildLists_remove/append and maintained storage. Then prove sourceTreeAddEdge_childParentConsistency and compose actual descent with visited/pending freshness. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.
