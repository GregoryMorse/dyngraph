# R01 turn255: initializer rebuild inputs and DFS observer

Exact claims: sourceUfInitGraphPrefix_rebuildInputs derives StorageLive,
both exact initialized graph memories and their GraphCellRegistry objects,
self.root/self.succ/self.pred and rejected_ops=0 through actual initializer
prefix. sourceUfInitGraphPrefix_dfsObserver composes native singleton root-list
allocation and actual whole DFS rebuild to preserve the existing self object,
owner and root/succ/pred field reads from the initialized endpoint.

Domains: first root needs only BEFORE StorageLive and actual prefix run. Second
root additionally needs BEFORE private ownership of self, actual allocation of
[root] and actual SourceWholeRebuildRun on that list and the initialized successor
graph. No initialized ownership premise: private init_oldOwner derives it by
actual native writes, liveness and graph allocation frames. All private tokens,
including zero, allowed. No original desired root/graph fields, desired AFTER
reads/frame/content/storage, heap retagging or SourceOuterMemory premise.
Native root-list allocation and do_dfs run are the existing normal execution
relations, not desired object observations. No new runtime constructor.

Proof: literal root assignment establishes root read; factor write, successor
allocation/write, predecessor allocation/write and four counter writes preserve
it by native attribute frames and object allocation freshness. Existing exact
initialized graph memory root supplies registries. Private ownership survives
attribute writes and actual graph allocations using ordinary BEFORE liveness.
The root-list allocation preserves self and graph registry, then the previous
whole rebuild observer root preserves self and owner through actual DFS.

Acceptance met: Lean4.35.0-rc3 focused target, one compiled module and 519 exact
cache hits. Attempt1 failed on reserved binder name prefix; renamed initRun,
and additionally eliminated the initialized ownership premise. Failed source
and log retained. Two public roots registered for controller audit. Unchanged
finite initializer AST/frozen sources binding matches; focused proof hashes
retained. Recursive source-prefix validation remains pending the preserved
256MiB failures; no retry or limit/checker change. Original/prepared sources,
audited witness and earlier proofs retained; no full audit run in this turn.

Exact endpoint: the initializer prefix still ends BEFORE _rebuild(). The second
root reaches AFTER the called do_dfs return and BEFORE assigning its returned
triple to self DFS fields. It does not model complete _rebuild, _full_uf_sweep,
counters, constructor or legal-history semantics. No graph-value preservation
claim is made from self-field preservation alone.

Next sourceUfRebuild_dfsResultFields must bind actual returned tuple witness,
SourceUfTupleUnpackRun and three literal DFS result attribute writes; reuse
ufAttributeAssign_read/namedFieldFrame for result fields and preserved inputs.
Then actual UF sweep, counters, chronological fixed-vertex histories, scratch/
forest/DSU layouts and other rejection paths remain. Whole D3 requires actual
NON-ADOPTING insertion/NON-TREE deletion preserving all jungle/tree, interval
and reverse-interval fields, including current semantic-node correspondence.
R01/D3/snapshot_binding remain partial. D1/D2, accepted repair/caller, totality,
physical/cost and both papers incomplete. Goal active; correction remains
prepared_unapplied/general_restoration_proved=false.
