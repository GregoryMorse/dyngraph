# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn61, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildPre_nativeCursorOwned: actual native allocation derives fresh private11 cursor ownership, receiver and zero index. Closed sourceTreeAddEdge_privateStack: actual virtual/real branches preserve private2 stack payload.

Closed sourceRebuildDescend_pendingTuples: actual node/edge/two pushes append distinct fresh parent/pre and child/None tuples, preserve both payloads and prior stack prefix. Closed sourceRebuildNativeNext_descentFrontier: actual native yield derives nonnegative index, selected child and incremented cursor; actual descent protects cursor and stores its reference in the suspended parent tuple.

Domain: BEFORE maintained storage, typed private2 stack/private11 cursor, actual succ-field receiver binding; row observation uses BEFORE iterable contents. No desired AFTER state, SourceOuterMemory or replay. Fixed-vertex scope; existing logical iterator erasure, physical Python refinement open.

Acceptance met for four-root dependency batch. Lean4.35.0-rc3 final focused pass: 1 compiled/435 exact cache hits. First two attempts exposed fresh-tuple witness identification and list normalization errors; all logs/SHA archived witnesses/rebuild_pending_frontier. Recursive binding preserves predecessors.

Controller audit 22397bbbc226 healthy: 1169 sources/9090 roots. Queue refreshed from hash-matching immutable audited ledger. Four new roots WIP pending trusted Stop capture/controller audit; whole statuses unchanged.

Next sourceRebuildDescend_existingTupleFrame: specialize owned-role mutation frames to private12 old tuples; compose actual node/edge/two-push histories and freshness, then induct actual pop/prepare/scan to prove global pending frontier. Compose source enumeration/exhaustion to derive sourceWholeRebuild_realRowCoverage.

Residual: global frontier/row coverage; Jungle/parent/clock correspondence; complete caller/sorted traversal; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.
