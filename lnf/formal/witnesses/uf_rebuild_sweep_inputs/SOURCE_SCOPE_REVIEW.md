# R01 turn259: actual UF sweep argument readiness and exactness

Exact claim: sourceUfRebuild_sweepInputs derives MaintainedBackendStorage,
predecessor GraphCellRegistry, private caller ownership and exact native
argument evaluation at the second _rebuild statement. sourceUfRebuild_sweepArguments_exact
identifies each actually evaluated local argument with the derived references.

Domain: ordinary BEFORE liveness, successor/predecessor registries, private
caller ownership (any token), self.pred native read and SAME actual
SourceUfRebuildDfsRun. No desired AFTER read/frame/storage/ownership or
SourceOuterMemory premise. No assumed sweep correctness/results. The exactness
root additionally takes only actual readonly native argument evaluation.
Graph dictionary/set aliases remain allowed. Fixed-vertex update scope unchanged.

Proof: reuse passed storage/ownership, predecessor registry, DFS result fields
and caller input frame for SAME actual run. Preserved predecessor field and
three actual DFS result references reduce four left-to-right attribute reads
into the actual argument tuple. Option/product injectivity identifies every
local argument. Native evaluator does not mutate heap, allocate, call the
sweep or synthesize its result. This proves call readiness only.

Source scope: new finite leaf reuses unchanged existing rebuild leaf and
checks the actual second statement (including call name, all four argument
orders and LHS result names) in original and prepared sources. It checks
original/prepared sweep AST equality and records its hash, without claiming
the body modeled/proved. Frozen native evaluator text matches those ordered
reads; module and complete source hashes retained and checked before/after.
Old binding products remain unchanged; new product is separately versioned.

Acceptance: Lean4.35.0-rc3 focused target passes, 1 compiled/523 exact cache
hits. First attempt left native Option bind reductions; second adds rfl to
finish the definitional reductions. Failed source/log archived. Two public
roots registered for controller audit. Finite leaf validation under256MiB
passes; recursive source gate remains pending preserved256MiB failures.
No full audit, runtime correction, checker/limit change or whole-row promotion.

Next sourceUfSweep_parentTypeSeed must derive actual loopParent/looptype
comprehensions and zero-key overrides from actual predecessor order, using
native fresh allocation/write. DSU construction, sweep loop/result assignments,
rebuild counter suffix and initializer ownership/chronological history remain.
Actual D3 non-adopting insertion/non-tree deletion still needs every jungle/tree,
interval/reverse field and current semantic-node correspondence. R01 and
snapshot_binding partial. D1/D2, accepted repair/caller, totality, physical/cost
and both papers incomplete. Goal active; correction prepared_unapplied,
general_restoration_proved=false. Prior roots/witnesses/guards preserved.
