module

import LNF.Reducible.SourceCallerConstructedOuterJungle
public import LNF.Reducible.SourceDeletionNativeNonTreeFrame

public section

/-! Actual D3 guards preserve the current Jungle, tree, clock payloads and
    reverse dictionary. Non-adoption is an observed source parent read. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceInsertionLiteral_nonAdopting_jungleMemory {V : Type u} [DecidableEq V]
    {J : LNF.Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {after : SourceTreeEnvironment (Option V)}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J) (pre : clock.pre = J.pre) (post : clock.post = J.post)
    (run : SourceInsertionLiteralRun layout none (some x) (some y) before env tree after)
    (nonAdoption : sourceTreeParentRead after.storage.heap (.reference layout.children.tree)
      (.integer (layout.children.label (some y))) ≠ some (.integer (layout.children.label (some x)))) :
    SourceOuterMemory layout none (some x) (some y) successors after.storage after.env after.tree clock ∧
      after.tree = tree ∧ after.tree.parent = jungleSourceParent J ∧
      ExistingObjectFrame before.heap after.storage.heap ∧
      (∀ name ∈ treeFields, readAttribute after.storage.heap (.reference layout.children.tree) name =
        readAttribute before.heap (.reference layout.children.tree) name) ∧
      (∀ address object, before.heap address = some object → ∀ key,
        readSubscript after.storage.heap (.reference address) key = readSubscript before.heap (.reference address) key) := by
  have frames := sourceInsertionLiteral_nonAdopting_allFields memory parents pre post run nonAdoption
  cases run with
  | @returned visited next recursiveToken hybridToken visit guard =>
    have current := (sourceVisitedStart_projection memory visit).1
    have defined := sourceOuter_afterLocal
      (sourceOuter_afterLocal current "insHybridDFSRecursive" (.local recursiveToken) (by decide))
      "insHybridDFS" (.local hybridToken) (by decide)
    exact ⟨defined,rfl,parents,frames⟩
  | active startup call =>
    have adopted := sourceOuter_literalCall_adopts memory parents pre post startup call
    exact False.elim (nonAdoption adopted.2.1)

theorem sourceDeletionLiteral_nonTree_jungleMemory {V : Type u}
    {J : LNF.Jungle V} {x y : V}
    {layout : SourceLoopLayout (Option V)} {successors : Option V → List (Option V)}
    {before : OwnedHeap} {env : Environment} {tree : HybridTree (Option V)} {clock : HybridClock (Option V)}
    {after : SourceTreeEnvironment (Option V)}
    {suffix : OwnedHeap → Environment → SourceTreeEnvironment (Option V) → Prop}
    (memory : SourceOuterMemory layout none (some x) (some y) successors before env tree clock)
    (parents : tree.parent = jungleSourceParent J)
    (nonTree : J.parent y ≠ some x)
    (run : SourceDeletionLiteralRun layout suffix before env tree after) :
    SourceOuterMemory layout none (some x) (some y) successors after.storage after.env after.tree clock ∧
      after.tree = tree ∧ after.tree.parent = jungleSourceParent J ∧
      ExistingObjectFrame before.heap after.storage.heap ∧
      (∀ name ∈ treeFields, readAttribute after.storage.heap (.reference layout.children.tree) name =
        readAttribute before.heap (.reference layout.children.tree) name) ∧
      (∀ address object, before.heap address = some object → ∀ key,
        readSubscript after.storage.heap (.reference address) key = readSubscript before.heap (.reference address) key) := by
  have decoded : tree.parent (some y) ≠ some (some x) := by
    intro equal
    have concrete : some (J.parent y) = some (some x) := by
      simpa only [parents,jungleSourceParent] using equal
    exact nonTree (Option.some.inj concrete)
  obtain ⟨current,same,frame⟩ := sourceDeletionLiteral_nativeNonTree_outerMemory memory decoded run
  have fields := sourceDeletionLiteral_nativeNonTree_allFields memory decoded run
  exact ⟨by simpa only [same] using current,same,by rw [same,parents],frame,fields.2⟩

end LNF.Reducible.DfsD3
