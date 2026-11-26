module

public import LNF.Reducible.SourceDfsLiteralBody

public section

/-! Literal stack/body/while-exit call and top-level guard alternatives. The
    non-adopting condition is the actual final Tree.pred[y] read != x; it is not
    an unchanged heap/Jungle premise. Active adoption is derived through source.
    Fresh early-return allocation frames EVERY pre-existing object and alias. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u
variable {N : Type u}

@[expose] def sourceTreeParentRead (heap : Heap) (tree key : Value) : Option Value := do
  let dictionary ← readAttribute heap tree "pred"
  readSubscript heap dictionary key

inductive SourceLiteralHybridCallRun [DecidableEq N] (layout : SourceLoopLayout N) (root : N)
    (before : SourceTreeEnvironment N) : SourceTreeEnvironment N → Prop where
  | call {frameAddress : Nat} {afterStack : OwnedHeap} {next : Environment} {after : SourceTreeEnvironment N}
      (stack : sourceStackStartStatement before.storage before.env frameAddress layout.stack = some (afterStack, next))
      (body : Reach (SourceLiteralBodyStep layout root) ⟨afterStack, next, before.tree⟩ after)
      (exit : sourceLoopContinues after.storage.heap after.env = some false) :
      SourceLiteralHybridCallRun layout root before after

theorem sourceLiteralHybridCall_projection [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {before after : SourceTreeEnvironment N}
    {clock : HybridClock N}
    (memory : SourceCalleeBeforeStack layout root target startNode successors before.storage before.env before.tree clock)
    (different : target ≠ source) (parent : before.tree.parent target = some source)
    (initialFalse : TreeAncestorRun before.tree.parent target (some startNode) false)
    (run : SourceLiteralHybridCallRun layout root before after) :
    ∃ state slots, state.storage = after.storage ∧
      SourceLoopMemory layout root target successors state after.env after.tree slots ∧
      state.control.stack = [] ∧ TargetEdgeFrame before.tree after.tree target := by
  cases run with
  | call stack body exit =>
    have initialMemory := sourceCallee_stack_projection memory stack
    have phases := sourceLiteralBodyRun_phases initialMemory different parent initialFalse body
    obtain ⟨state, slots, storage, currentMemory, targetFrame, phase⟩ :=
      sourceHybridRun_projection initialMemory different parent initialFalse phases
    have currentExit : sourceLoopContinues state.storage.heap after.env = some false := by simpa [storage] using exit
    have emptySlots : slots = [] := by
      cases slots with
      | nil => rfl
      | cons top rest =>
        have continues := sourceLoopContinues_nonempty currentMemory
        rw [currentExit] at continues
        cases continues
    have empty : state.control.stack = [] := by rw [← currentMemory.privateState.frames, emptySlots]; rfl
    exact ⟨state, slots, storage, currentMemory, empty, targetFrame⟩

theorem sourceLiteralHybridCall_actualParentRead [DecidableEq N] {layout : SourceLoopLayout N}
    {root source target startNode : N} {successors : N → List N} {before after : SourceTreeEnvironment N}
    {clock : HybridClock N}
    (memory : SourceCalleeBeforeStack layout root target startNode successors before.storage before.env before.tree clock)
    (different : target ≠ source) (parent : before.tree.parent target = some source)
    (initialFalse : TreeAncestorRun before.tree.parent target (some startNode) false)
    (run : SourceLiteralHybridCallRun layout root before after) :
    after.tree.parent target = some source ∧
      sourceTreeParentRead after.storage.heap (.reference layout.children.tree) (.integer (layout.children.label target)) =
        some (.integer (layout.children.label source)) := by
  obtain ⟨state, slots, storage, currentMemory, empty, targetFrame⟩ :=
    sourceLiteralHybridCall_projection memory different parent initialFalse run
  have currentParent := targetFrame.1.trans parent
  have read := currentMemory.hierarchy.hierarchy.parentReads target
  rw [storage] at read
  have field := currentMemory.hierarchy.hierarchy.parentField
  rw [storage] at field
  exact ⟨currentParent, by simpa [sourceTreeParentRead, field, currentParent, sourceNodeValue] using read⟩

variable {V : Type u}

theorem sourceOuter_literalCall_adopts [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {started after : SourceTreeEnvironment (Option V)}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (startup : SourceOuterStartRun layout none (some x) (some y) before env tree started)
    (call : SourceLiteralHybridCallRun layout none started after) :
    after.tree.parent (some y) = some (some x) ∧
      sourceTreeParentRead after.storage.heap (.reference layout.children.tree) (.integer (layout.children.label (some y))) =
        some (.integer (layout.children.label (some x))) ∧ J.parent y ≠ some x := by
  obtain ⟨startNode, callee, different, parent, initialFalse, forward, notOld⟩ :=
    sourceOuterStart_jungle_projection memory parents pre post startup
  obtain ⟨parent, read⟩ := sourceLiteralHybridCall_actualParentRead callee different parent initialFalse call
  exact ⟨parent, read, notOld⟩

inductive SourceInsertionLiteralRun [DecidableEq N] (layout : SourceLoopLayout N) (root source target : N)
    (before : OwnedHeap) (env : Environment) (tree : HybridTree N) : SourceTreeEnvironment N → Prop where
  | returned {visited : OwnedHeap} {next : Environment} {recursiveToken hybridToken : Nat}
      (visit : sourceVisitedStartStatement before env layout.visited = some (visited, next))
      (guard : evaluateGuard visited.heap (sourceInsertionDefinitions next recursiveToken hybridToken)
        insertionProgram.returnGuard = some true) :
      SourceInsertionLiteralRun layout root source target before env tree
        ⟨visited, sourceInsertionDefinitions next recursiveToken hybridToken, tree⟩
  | active {started after : SourceTreeEnvironment N}
      (startup : SourceOuterStartRun layout root source target before env tree started)
      (call : SourceLiteralHybridCallRun layout root started after) :
      SourceInsertionLiteralRun layout root source target before env tree after

@[expose] def ExistingObjectFrame (before after : Heap) : Prop :=
  ∀ address object, before address = some object → after address = before address

theorem allocateOwned_existingObjects {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (run : allocateOwned before address role object = some after) : ExistingObjectFrame before.heap after.heap := by
  have fresh := allocateOwned_fresh run
  obtain ⟨heap, owners⟩ := allocateOwned_result run
  intro location oldObject oldRead
  have different : location ≠ address := by
    intro same
    rw [same, fresh] at oldRead
    cases oldRead
  simp [heap, replaceObject, different]

theorem sourceVisitedStart_existingObjects {before after : OwnedHeap} {env next : Environment} {address : Nat}
    (run : sourceVisitedStartStatement before env address = some (after, next)) : ExistingObjectFrame before.heap after.heap := by
  cases allocate : allocateOwned before address privateVisitedRole (.set []) with
  | none => simp [sourceVisitedStartStatement, allocate] at run
  | some allocated =>
    have equal : allocated = after ∧ bindEnvironment env "visited" (.reference address) = next := by
      simpa [sourceVisitedStartStatement, allocate] using run
    rcases equal with ⟨heapEq, envEq⟩
    subst allocated
    exact allocateOwned_existingObjects allocate

theorem existingObjects_attribute {before after : Heap} {address : Nat} {object : Object}
    (frame : ExistingObjectFrame before after) (typed : before address = some object) (name : String) :
    readAttribute after (.reference address) name = readAttribute before (.reference address) name := by
  simp only [readAttribute, frame address object typed]

theorem existingObjects_subscript {before after : Heap} {address : Nat} {object : Object}
    (frame : ExistingObjectFrame before after) (typed : before address = some object) (key : Value) :
    readSubscript after (.reference address) key = readSubscript before (.reference address) key := by
  cases key <;> simp [readSubscript, frame address object typed]

theorem sourceInsertionLiteral_nonAdopting_frame [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {after : SourceTreeEnvironment (Option V)}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after)
    (nonAdoption : sourceTreeParentRead after.storage.heap (.reference layout.children.tree)
      (.integer (layout.children.label (some y))) ≠ some (.integer (layout.children.label (some x)))) :
    ExistingObjectFrame before.heap after.storage.heap := by
  cases run with
  | returned visit guard => exact sourceVisitedStart_existingObjects visit
  | active startup call =>
    have adopted := sourceOuter_literalCall_adopts memory parents pre post startup call
    exact False.elim (nonAdoption adopted.2.1)

theorem sourceInsertionLiteral_nonAdopting_allFields [DecidableEq V] {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {after : SourceTreeEnvironment (Option V)}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after)
    (nonAdoption : sourceTreeParentRead after.storage.heap (.reference layout.children.tree)
      (.integer (layout.children.label (some y))) ≠ some (.integer (layout.children.label (some x)))) :
    ExistingObjectFrame before.heap after.storage.heap ∧
      (∀ name ∈ treeFields, readAttribute after.storage.heap (.reference layout.children.tree) name =
        readAttribute before.heap (.reference layout.children.tree) name) ∧
      (∀ address object, before.heap address = some object → ∀ key,
        readSubscript after.storage.heap (.reference address) key = readSubscript before.heap (.reference address) key) := by
  have frame := sourceInsertionLiteral_nonAdopting_frame memory parents pre post run nonAdoption
  obtain ⟨object, typed⟩ := memory.live layout.children.tree .treeAttributes memory.hierarchy.hierarchy.children.treeOwned
  exact ⟨frame, fun name member => existingObjects_attribute frame typed name,
    fun address object typed key => existingObjects_subscript frame typed key⟩

end LNF.Reducible.DfsD3
