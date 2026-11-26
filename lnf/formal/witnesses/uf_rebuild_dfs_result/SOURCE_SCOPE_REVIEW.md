# R01 turn256: actual DFS return and caller result fields

Exact claims: sourceUfRebuild_dfsResultFields derives self.dfs_tree/int/revint
reads with exact layout.tree/intervals/reverse pointers, from actual first UF
_rebuild statement. sourceUfRebuild_dfsInputFields preserves self.root/succ/pred
reads through that same run. Acceptance includes literal root read, singleton
list allocation, later succ evaluation, actual DFS setup/seed/while/return
allocation, native arity-three unpack and left-to-right attribute assignments.

SourceUfRebuildDfsRun refines existing SourceWholeRebuildRun to retain its
actual returned tuple allocation address. It cannot select an arbitrary array
from the AFTER heap: the unpack tuple is precisely the allocation witness in
the same constructor. The proof derives tuple contents from allocateOwned_new_role,
compares native unpack read, derives locals from actual indices and establishes
fields from writes. No preselected correct local or endpoint observation.
Input frames reuse the same setup/seed/loop/return to construct the existing
whole DFS run; they frame self through root-list allocation and DFS, then use
native named-field frames for the three result writes.

Domains: result root needs only actual SourceUfRebuildDfsRun. Input frame adds
BEFORE StorageLive, graph registry and private ownership of self, any token.
Actual argument reads are actions in run, not desired AFTER observations. No
AFTER storage/read/frame, retagged heap or SourceOuterMemory premise. This is
finite normal execution, not termination/totality or complete constructor.

Lean4.35.0-rc3 focused target passed: 1 compiled/520 exact cache hits. First
attempt exposed inaccessible implicit constructor variables and an untyped heap
hole; second names actual states/values explicitly. Failed source/log retained.
Two public roots registered for controller audit. New finite leaf checks exact
whole _rebuild AST in original/prepared sources, both frozen source hashes
before/after, prior initializer binding unchanged, current proof hash and roots.
It marks only the first statement modeled and every sweep/counter suffix
statement unmodeled. This finite check does not clear the recursive prefix
binding gate, whose unchanged 256MiB failures remain preserved. No cap/checker
change, full audit or correction application.

Next sourceUfRebuild_dfsStorage derives maintained backend and graph registries
through these result writes from native type/ownership separation. Then bind
actual _full_uf_sweep input/results, complete initializer ownership composition,
rebuild counters and chronological fixed-vertex histories. Scratch/forest/DSU
layout, other rejection paths and Jungle/clock/current node correspondence
remain. Actual NON-ADOPTING insertion/NON-TREE deletion must preserve all tree,
jungle, interval and reverse-interval fields for whole D3. R01/snapshot_binding
partial; D1/D2, accepted repair/caller, totality, physical/cost and both papers
incomplete. Goal active. Correction prepared_unapplied and
general_restoration_proved=false; original sources/witness/prior proofs retained.
