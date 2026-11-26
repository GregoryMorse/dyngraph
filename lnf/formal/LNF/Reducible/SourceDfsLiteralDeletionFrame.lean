module

public import LNF.Reducible.SourceDfsLiteralCall

public section

/-! Actual deletion guard after fresh visited and three inert definitions.
    The continuation is arbitrary: non-tree input excludes it from actual guard
    reads. Every old object/field/key/alias is framed by fresh allocation alone. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def sourceDeletionDefinitions (env : Environment) (recursiveToken hybridToken locateToken : Nat) : Environment :=
  bindEnvironment (bindEnvironment (bindEnvironment env "delHybridDFSRecursive" (.local recursiveToken))
    "delHybridDFS" (.local hybridToken)) "locateNextTrigger" (.local locateToken)

theorem sourceOuter_deletion_guard_read {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {state : OwnedHeap} {env : Environment} {tree : HybridTree N} {clock : HybridClock N}
    (memory : SourceOuterMemory layout root source target successors state env tree clock) :
    evaluateGuard state.heap env deletionProgram.returnGuard =
      some (decide (sourceNodeValue layout.children.label (tree.parent target) ≠ .integer (layout.children.label source))) := by
  have field : readAttribute state.heap (.reference layout.children.tree) "pred" = some (.reference layout.parent) :=
    memory.hierarchy.hierarchy.parentField
  have parentRead : readSubscript state.heap (.reference layout.parent) (.integer (layout.children.label target)) =
      some (sourceNodeValue layout.children.label (tree.parent target)) := memory.hierarchy.hierarchy.parentReads target
  simp [evaluateGuard, deletionProgram, evaluate, memory.bindings.tree, memory.bindings.target,
    memory.bindings.source, field, parentRead, compareValues]

inductive SourceDeletionLiteralRun (layout : SourceLoopLayout N)
    (suffix : OwnedHeap → Environment → SourceTreeEnvironment N → Prop)
    (before : OwnedHeap) (env : Environment) (tree : HybridTree N) : SourceTreeEnvironment N → Prop where
  | returned {visited : OwnedHeap} {next : Environment} {recursiveToken hybridToken locateToken : Nat}
      (visit : sourceVisitedStartStatement before env layout.visited = some (visited, next))
      (guard : evaluateGuard visited.heap (sourceDeletionDefinitions next recursiveToken hybridToken locateToken)
        deletionProgram.returnGuard = some true) :
      SourceDeletionLiteralRun layout suffix before env tree
        ⟨visited, sourceDeletionDefinitions next recursiveToken hybridToken locateToken, tree⟩
  | active {visited : OwnedHeap} {next : Environment} {recursiveToken hybridToken locateToken : Nat}
      {after : SourceTreeEnvironment N}
      (visit : sourceVisitedStartStatement before env layout.visited = some (visited, next))
      (guard : evaluateGuard visited.heap (sourceDeletionDefinitions next recursiveToken hybridToken locateToken)
        deletionProgram.returnGuard = some false)
      (rest : suffix visited (sourceDeletionDefinitions next recursiveToken hybridToken locateToken) after) :
      SourceDeletionLiteralRun layout suffix before env tree after

variable {V : Type u}

theorem sourceDeletionLiteral_nonTree_frame {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {after : SourceTreeEnvironment (Option V)} {suffix : OwnedHeap → Environment → SourceTreeEnvironment (Option V) → Prop}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (nonTree : ¬ J.realTreeEdge x y)
    (run : SourceDeletionLiteralRun layout suffix before env tree after) :
    ExistingObjectFrame before.heap after.storage.heap := by
  cases run with
  | returned visit guard => exact sourceVisitedStart_existingObjects visit
  | @active visited next recursiveToken hybridToken locateToken _ visit guard rest =>
    obtain ⟨visitedMemory, visitedView, visitedRef⟩ := sourceVisitedStart_projection memory visit
    have definedMemory := sourceOuter_afterLocal
      (sourceOuter_afterLocal (sourceOuter_afterLocal visitedMemory "delHybridDFSRecursive" (.local recursiveToken) (by decide))
        "delHybridDFS" (.local hybridToken) (by decide)) "locateNextTrigger" (.local locateToken) (by decide)
    have guardRead := sourceOuter_deletion_guard_read definedMemory
    have different : J.parent y ≠ some x := nonTree
    have labelDifferent : layout.children.label (J.parent y) ≠ layout.children.label (some x) :=
      fun equal => different (layout.children.label_injective equal)
    have actualTrue : evaluateGuard visited.heap (sourceDeletionDefinitions next recursiveToken hybridToken locateToken)
        deletionProgram.returnGuard = some true := by
      dsimp only [sourceDeletionDefinitions]
      rw [guardRead, parents]
      simp [jungleSourceParent, sourceNodeValue, labelDifferent]
    have impossible := actualTrue.symm.trans guard
    cases impossible

theorem sourceDeletionLiteral_nonTree_allFields {J : Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {after : SourceTreeEnvironment (Option V)} {suffix : OwnedHeap → Environment → SourceTreeEnvironment (Option V) → Prop}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (nonTree : ¬ J.realTreeEdge x y)
    (run : SourceDeletionLiteralRun layout suffix before env tree after) :
    ExistingObjectFrame before.heap after.storage.heap ∧
      (∀ name ∈ treeFields, readAttribute after.storage.heap (.reference layout.children.tree) name =
        readAttribute before.heap (.reference layout.children.tree) name) ∧
      (∀ address object, before.heap address = some object → ∀ key,
        readSubscript after.storage.heap (.reference address) key = readSubscript before.heap (.reference address) key) := by
  have frame := sourceDeletionLiteral_nonTree_frame memory parents nonTree run
  obtain ⟨object, typed⟩ := memory.live layout.children.tree .treeAttributes memory.hierarchy.hierarchy.children.treeOwned
  exact ⟨frame, fun name member => existingObjects_attribute frame typed name,
    fun address object typed key => existingObjects_subscript frame typed key⟩

end LNF.Reducible.DfsD3
