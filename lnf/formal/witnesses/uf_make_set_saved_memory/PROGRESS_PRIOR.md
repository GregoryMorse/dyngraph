# Current proof state — 2026-10-09

Goal active: both papers, reducible first; completion flags false. snapshot_binding/whole D3 partial; correction prepared/unapplied.

Closed this batch: sourceOfflineDsuItemRun_existingFrame proves every originally defined native object unchanged through fresh DSU item allocation and actual value/parent/rank assignments. SourceUfMakeSetRun models both original graph.py branches: present key returns; absent key constructs and inserts into the same read forest. sourceUfMakeSetRun_existingFrame proves every original object outside that forest unchanged. BEFORE native object typing and original forest-read separation suffice; no desired AFTER premise. Constructor freshness derives separation from every existing object.

Focused Lean4.35.0-rc3 commit470d5ce: SourceUfMakeSetFrames passes 1 compiled/224 exact cache hits. Two placeholder tactic failures retained in witnesses/uf_make_set_frames. Three public roots/imports registered. UF_MAKE_SET_FRAMES_SOURCE_BINDING.json binds original graph.py bytes/makeSet/item constructor ASTs and preserves predecessor bindings. WIP pending controller audit; queue refreshed from matching audited ledger; whole statuses unchanged.

Reuse audited SourceUfRejectionWitness and existing full helper, links, parent/rank, native item order/object and depth-mode proofs. Current complete helper probe is SourceUfOperationsRun; registration/DFS/sweep/rebuild/shared rejection remain uncomposed.

Next exact lemma: sourceUfMakeSetRun_savedMemoryFrame. Signature: ordinary live storage, captured saved-memory/private ownership and forest private72 BEFORE role plus actual makeSet run imply saved-private object/owner frame. Tactic: derive address separation from incompatible owner roles; apply makeSet existing frame; use allocation old-owner preservation and literal write owners. Acceptance: captured snapshot/private copies survive actual registration subcall, including both membership branches.

Residual: entire add_node graph/DFS/loop writes; constructor/caller original item/self separation; actual DFS/sweep/rebuild/rejection caller and graph/fresh-key cleanup; whole D3/all17 legal source reads; D1/D2/accepted repair/caller/totality/native/physical/cost and both completion gates. No row promoted.
