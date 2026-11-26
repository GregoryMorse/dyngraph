# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn91, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildNativeNext_unfinishedPost: owned native cursor advance protects interval-list rows. Closed sourceRebuildDescend_unfinishedPost: actual tree node/edge effects and tuple pushes preserve interval dictionary and existing payloads. Closed sourceRebuildExitClock_unfinishedPost for other labels using ownership separation, and sourceRebuildExitClock_postClosed for the executed node using its integer slot write and reverse write.

Closed sourceRebuildScan_pendingPostConservation by actual skip/child/exhausted induction. Its AFTER pending representation and coverage are derived. Descent binds the active node to the executed parent tuple push; exhaustion excludes its exited node. No unchanged AFTER heap is assumed.

Domain: actual finite native/default scan; BEFORE maintained storage, actual pending rows, owned/typed cursor, successor-field binding, interval payload shape and unfinished coverage by active node or pending rows. Fixed-vertex caller scope remains inherited. No desired AFTER reads, completed-post premise, semantic tree certificate or SourceOuterMemory.

Acceptance met for scan conservation only. Lean4.35.0-rc3 final focused pass: one compiled, 467 exact cache hits. Four attempt logs/SHA archived in witnesses/rebuild_pending_posts. Versioned binding preserves predecessors.

Controller boundary dc2ccea6051c: 1204 sources/9187 roots, healthy. Queue refreshed from hash-matching immutable audited ledger. Five new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildPrepare_pendingPostConservation: split fresh/resume; frame old interval keys/payloads through visited insertion, allocation/key write and reverse write; new row belongs to active node. Then private-stack pop partitions rows, while induction composes scan, and executed empty stack excludes None. Actual seed/return/caller binding follows.

Residual: whole completed exits; native child/parent domains; Jungle/parent/clock semantic correspondence; sorted traversal; remaining12; whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.
