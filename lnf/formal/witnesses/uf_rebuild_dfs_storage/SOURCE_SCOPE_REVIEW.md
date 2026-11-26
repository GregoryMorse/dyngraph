# R01 turn257: actual DFS result backend storage

Exact claim: sourceUfRebuild_dfsStorage derives MaintainedBackendStorage after
the actual first UF _rebuild statement, and retains self private ownership.
This includes StorageLive, TreeFieldRegistry, ChildCellRegistry, TimestampStorage
and the actual DFS successor GraphCellRegistry. The existing result-field and
input-field theorems refer to the SAME actual SourceUfRebuildDfsRun.

Domain: only ordinary BEFORE StorageLive, actual successor graph registry,
self private ownership and actual SourceUfRebuildDfsRun. All private tokens
allowed, including zero and graph tags 5/6. No desired AFTER backend/storage,
ownership/read/frame, heap retagging or SourceOuterMemory premise. The graph
registry conclusion is the successor registry, not yet predecessor registry.

Proof: actual root-list allocation preserves original caller ownership/graph
registry. Actual setup and seed derive maintained backend storage, and actual
while history plus return tuple allocation preserve it. Existing whole rebuild
observer frame derives caller ownership at return. Each actual caller result
attribute write preserves backend storage: native write yields private role
frame; tree attribute role differs from any private token; child dictionary/
lists and interval dictionary roles differ likewise. Existing field/child/
timestamp transport lemmas supply their registries and native assignment
supplies liveness. Graph dictionary and set objects cannot alias the attribute
receiver by native type, so they survive without graph-token exclusions.
Assignment owners are unchanged; all three native result writes are composed.
The small private role/type transport helpers add no source runtime action.

Acceptance met: Lean4.35.0-rc3 focused build, 1 compiled/521 exact cache hits.
First attempt required explicitly unfolding StorageLive for owner-function
transport; second adds that reduction. Failed source/log retained. One public
root registered for controller audit. Existing original/prepared _rebuild AST
and frozen source binding remains exactly unchanged. New focused manifest
hashes this additional proof. Finite leaf does not clear recursive source-prefix
gate; unchanged 256MiB failures remain preserved. No full audit, resource/checker
change, runtime source edit or correction application.

Next exact root sourceUfRebuild_predecessorRegistry must transport an ordinary
BEFORE predecessor registry across the actual first statement, using existing
owned/native graph mutation frames for setup/seed/while/return and result writes.
Then bind all actual _full_uf_sweep argument reads/storage/results. Initializer
ownership composition, rebuild counters, chronological fixed-vertex histories,
scratch/forest/DSU layout and other rejection paths remain open. Actual D3
NON-ADOPTING insertion/NON-TREE deletion must preserve every tree/jungle,
interval and reverse-interval field, including current semantic-node layout.
R01/D3/snapshot_binding partial. D1/D2, accepted repair/caller, totality,
physical/cost and both papers incomplete. Goal active; correction remains
prepared_unapplied/general_restoration_proved=false. Earlier proofs, witness,
source bindings and original baseline retained.
