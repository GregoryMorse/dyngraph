# Current proof state — 2026-10-12

Goal active/incomplete; R01 turn115; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Actual default Tree.add_edge derives its unparented guard from the executed header and computes all partial child/parent payloads: virtual root_succ append preserves these rows; real root erase/source append/parent write changes exactly the derived rows and preserves dictionary order. Old consistency and duplicate-free lists imply new consistency and uniqueness for actual native outputs. Six roots; no AFTER invariant or SourceOuterMemory premise.

Exact domain: Native default edge operation over BEFORE maintained storage, exact succ/pred/root_succ fields, parent/root-array types, partial SnapshotDictionaryLists and actual root/source rows. Consistency/uniqueness use BEFORE invariants; the old virtual-parent value is derived from execution. Partial rows allow vertices not yet constructed. First-occurrence remove requires duplicate-free lists.

Acceptance met for actual edge payloads, consistency and uniqueness. Focused Lean4.35.0-rc3 passed two targets, 1 compiled each/260 and 261 cache hits. Payload attempt2 replaced recursive simplification with direct typed lookup; consistency first attempt. Three logs/SHA retained; six roots/versioned binding registered for trusted capture/controller audit. No whole-scope promotion.

Controller boundary c0a798035ce6 verified 1237 sources/9339 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma/tactic: Next sourceRebuildDescend_childParentConsistency: compose actual fresh-node and edge data/invariants, then frame partial child/parent payloads through executed tuple pushes using passed arrayFrame/dictionaryFrame. Derive child/parent absence from actual visited/pending loop history before whole rebuild consistency. Semantic Jungle/clock correspondence, timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.
