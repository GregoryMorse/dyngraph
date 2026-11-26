# R01 turn254: whole rebuild observer frame

Exact claim: sourceWholeRebuild_observerAttributeFrame preserves the entire
existing native caller attribute object AND its owner through actual
SourceWholeRebuildRun. Acceptance includes setup, fresh tree/clock construction,
actual traversal while history and returned tuple allocation, rather than just
the traversal loop. This finite dependency is needed to bind UF initialization
and rebuild inputs to subsequent caller histories.

Domain: ordinary BEFORE StorageLive, GraphCellRegistry, observer attribute
object typing and privateStorage token ownership, plus actual whole rebuild
run. No restriction on token (zero allowed). No desired AFTER frame/content/
read/storage, assumed unchanged after-state, taggedNativeGraph retagging or
SourceOuterMemory input. The run is existing modeled dfs.do_dfs source control;
this theorem is a frame property, not totality, DFS semantic correctness or a
proof of UF _full_uf_sweep. No new runtime constructor or source action.

Proof: five actual setup allocations preserve old private storage by liveness.
Existing sourceBackendSeed_privateFrame protects it through fresh backend seed.
sourceRebuildSetupSeed_maintained supplies traversal storage; actual loop yields
sourceRebuildWhile_history. Existing maintainedHistory_observerAttributeFrame
preserves attributes by native type separation, and maintainedHistory_oldOwners
preserves ownership. Allocation liveness protects both through final tuple.

Acceptance met: focused Lean4.35.0-rc3 build passed first attempt, one module
compiled, 518 exact cache hits. One public root registered for controller audit.
Unchanged finite initializer AST/frozen source binding still matches; focused
proof hash retained. This does not clear the recursive source-binding gate,
whose original 256MiB failures remain preserved. No full audit or checker/cap
change. Original/prepared runtime sources and prior witness/proofs unchanged.

Next exact lemma sourceUfInitGraphPrefix_rebuildInputs derives self.root read
alongside exact graph memories/registries and liveness from initializer prefix,
using actual root assignment, native attribute frames and allocation frames.
Then bind actual root-list argument allocation, DFS result assignments, UF
sweep, counters and chronological fixed-vertex histories. Scratch/forest/DSU
layout, other rejection paths and semantic node correspondence remain open.
Whole D3 still requires all jungle/tree, interval and reverse-interval fields
through actual NON-ADOPTING insertion and NON-TREE deletion in dfs.py. No whole
D3/caller closure from this auxiliary frame. D1/D2, accepted repair/caller,
totality and physical/cost remain separate. Both papers incomplete; Goal active;
correction prepared_unapplied/general_restoration_proved=false.
