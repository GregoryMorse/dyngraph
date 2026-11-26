module

public import LNF.Reducible.SourceDfsLiteralDeletionFrame

public section

/-! Actual non-tree guard with the decoded current parent as its premise.
    The suffix is arbitrary and excluded by executing the literal guard.
    No semantic Jungle, desired AFTER reads or unchanged-state premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

private theorem definedMemory {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {state : OwnedHeap} {env : Environment}
    {tree : HybridTree N} {clock : HybridClock N}
    (memory : SourceOuterMemory layout root source target successors state env tree clock)
    (recursiveToken hybridToken locateToken : Nat) :
    SourceOuterMemory layout root source target successors state
      (sourceDeletionDefinitions env recursiveToken hybridToken locateToken) tree clock :=
  sourceOuter_afterLocal
    (sourceOuter_afterLocal (sourceOuter_afterLocal memory "delHybridDFSRecursive" (.local recursiveToken) (by decide))
      "delHybridDFS" (.local hybridToken) (by decide)) "locateNextTrigger" (.local locateToken) (by decide)

theorem sourceDeletionLiteral_nativeNonTree_outerMemory {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : OwnedHeap} {env : Environment}
    {tree : HybridTree N} {clock : HybridClock N} {after : SourceTreeEnvironment N}
    {suffix : OwnedHeap → Environment → SourceTreeEnvironment N → Prop}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (nonTree : tree.parent target ≠ some source)
    (run : SourceDeletionLiteralRun layout suffix before env tree after) :
    SourceOuterMemory layout root source target successors after.storage after.env tree clock ∧
      after.tree = tree ∧ ExistingObjectFrame before.heap after.storage.heap := by
  cases run with
  | returned visit guard =>
    exact ⟨definedMemory (sourceVisitedStart_projection memory visit).1 _ _ _,rfl,
      sourceVisitedStart_existingObjects visit⟩
  | @active visited next recursiveToken hybridToken locateToken _ visit guard rest =>
    have current := definedMemory (sourceVisitedStart_projection memory visit).1 recursiveToken hybridToken locateToken
    have guardRead := sourceOuter_deletion_guard_read current
    have differentValue : sourceNodeValue layout.children.label (tree.parent target) ≠
        .integer (layout.children.label source) := by
      intro equal
      exact nonTree (sourceNodeValue_injective _ layout.children.label_injective
        (by simpa only [sourceNodeValue] using equal))
    have actualTrue : evaluateGuard visited.heap (sourceDeletionDefinitions next recursiveToken hybridToken locateToken)
        deletionProgram.returnGuard = some true := by
      rw [guardRead]
      simp [differentValue]
    cases actualTrue.symm.trans guard

theorem sourceDeletionLiteral_nativeNonTree_frame {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : OwnedHeap} {env : Environment}
    {tree : HybridTree N} {clock : HybridClock N} {after : SourceTreeEnvironment N}
    {suffix : OwnedHeap → Environment → SourceTreeEnvironment N → Prop}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (nonTree : tree.parent target ≠ some source)
    (run : SourceDeletionLiteralRun layout suffix before env tree after) :
    ExistingObjectFrame before.heap after.storage.heap :=
  (sourceDeletionLiteral_nativeNonTree_outerMemory memory nonTree run).2.2

theorem sourceDeletionLiteral_nativeNonTree_allFields {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before : OwnedHeap} {env : Environment}
    {tree : HybridTree N} {clock : HybridClock N} {after : SourceTreeEnvironment N}
    {suffix : OwnedHeap → Environment → SourceTreeEnvironment N → Prop}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (nonTree : tree.parent target ≠ some source)
    (run : SourceDeletionLiteralRun layout suffix before env tree after) :
    ExistingObjectFrame before.heap after.storage.heap ∧
      (∀ name ∈ treeFields, readAttribute after.storage.heap (.reference layout.children.tree) name =
        readAttribute before.heap (.reference layout.children.tree) name) ∧
      (∀ address object, before.heap address = some object → ∀ key,
        readSubscript after.storage.heap (.reference address) key = readSubscript before.heap (.reference address) key) := by
  have frame := sourceDeletionLiteral_nativeNonTree_frame memory nonTree run
  obtain ⟨object,typed⟩ := memory.live layout.children.tree .treeAttributes memory.hierarchy.hierarchy.children.treeOwned
  exact ⟨frame,fun name member => existingObjects_attribute frame typed name,
    fun address object typed key => existingObjects_subscript frame typed key⟩

end LNF.Reducible.DfsD3
