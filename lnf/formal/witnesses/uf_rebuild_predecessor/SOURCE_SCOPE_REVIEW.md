# R01 turn258: actual DFS predecessor registry transport

Exact claim: maintainedHistory_otherGraphRegistry preserves an arbitrary graph
registry through actual maintained backend history. sourceUfRebuild_predecessorRegistry
applies it to the actual DFS first statement in UF _rebuild, deriving the
predecessor registry after all three actual caller result writes.

Domain: ordinary BEFORE StorageLive, successor and predecessor GraphCellRegistry,
and actual SourceUfRebuildDfsRun. No self owner, disjoint graph dictionaries,
disjoint set cells, desired AFTER storage/read/ownership/frame, unchanged heap,
retagging or SourceOuterMemory premise. History helper requires ordinary BEFORE
MaintainedBackendStorage and registry plus actual primitive history. Set contents
may change; conclusion asserts native registry shape and roles, not snapshot rollback.
Fixed-vertex edge-update paper scope remains unchanged.

Proof: induction on actual MaintainedBackendHistory covers all twelve constructors.
Allocation uses freshness; child/interval array stores use owned dictionary role
separation and native allocation; array/set mutations use native type separation.
Graph stores permit shared targets/cells using existing other-registry store lemma;
all deletes use actual dictionary deletion, including aliasing. Other writes use
actual target role and allowed auxiliary-role separation. Actual root-list and
five setup allocations preserve predecessor registry; actual seed private frame,
actual loop history and actual return allocation compose. Native attribute result
writes preserve dictionary/set registry by object type. No new runtime action.

Acceptance met: Lean4.35.0-rc3 focused target passed first attempt, 1 compiled and
522 exact cache hits. Two public roots registered for controller audit. Existing
original/prepared whole _rebuild AST and frozen source leaf are unchanged, verified
under 256MiB. Focused manifest hashes this new proof module separately. Finite
leaf does not clear recursive source binding: preserved 256MiB failures remain.
No full audit, runtime correction application, checker or resource-limit change.

Next sourceUfRebuild_sweepInputs composes passed exact result/input reads, backend
storage and predecessor registry for the SAME actual run, then binds actual
_full_uf_sweep reads/results. Initializer ownership, chronological fixed-vertex
history, scratch/forest/DSU layout, counters and other rejection paths remain.
Actual D3 non-adopting insertion/non-tree deletion still requires every jungle/tree,
interval/reverse field and current semantic-node correspondence. R01/D3/snapshot
binding partial; D1/D2, accepted repair/caller, totality, physical/cost and both
papers incomplete. Goal active; correction prepared_unapplied and
general_restoration_proved=false. Prior proofs, witnesses and guards preserved.
