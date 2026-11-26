# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn93, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceTreeAddNode_parentDictionaryView: actual default node parent assignment derives parent dictionary typing and attribute binding after its root-child append. No BEFORE parent-view premise is needed for this result.

Closed sourceTreeAddEdge_childDictionaryFrame and sourceTreeAddEdge_parentRow: actual default edge preserves child dictionary and sets target parent to the exact source integer. Reused treeAddCore_parent, including virtual-root early return.

Closed sourceRebuildDescend_childParentRows: composes passed sourceTreeAddNode_rowKey, edge frames and existing sourceRebuildTuplePush_dictionaryFrame through both executed pushes. Final maintained ChildCellRegistry supplies owned child-array typing. Derives child key/owner/array, parent attribute/dictionary type and exact integer-parent lookup.

Domain: BEFORE maintained backend storage and actual default node/edge plus two tuple-push executions. Parent view is derived from the actual node assignment. No desired AFTER reads, SourceOuterMemory, semantic tree certificate, stack-owner or unchanged-state premise. Whole fixed-vertex caller/visited domain remains residual.

Acceptance met for the exact descent dependency. Lean4.35.0-rc3 final focused pass: one compiled, 473 exact cache hits. Three logs/SHA archived in witnesses/rebuild_child_parent_rows. Versioned binding passed direct CLI under the same 256MiB cap/default recursion limit; predecessors preserved.

Controller boundary eb12510280b5: 1207 sources/9201 roots, healthy. Queue refreshed from hash-matching immutable audited ledger. Four new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildDescend_existingRowDomains: preserve old child keys using sourceTreeAddNode_oldRowKey and edge/tuple frames; preserve other-key integer parents through actual node/edge writes, using new-child exact binding for that key. Then pending provenance and prepare/scan/while with actual seed root derive visited and caller row domains.

Residual: native visited/caller child/parent domains; timestamp order/reverse exactness; Jungle/parent/clock semantic correspondence; sorted traversal; remaining12; whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.
