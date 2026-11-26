module

import LNF.Reducible.SourceDfsDeletionOuterRun
public import LNF.Reducible.SourceDfsRegistrationOuterReads

public section

/-! The literal parent guard derives all row lookup frames for non-tree EDGE
removal. The constructor composition derives five reads for registered vertices
plus virtual0. Graph/caller synchronization and other histories remain open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDeletionWhole_nonTree_rowReads {before after : OwnedHeap}
    {tree children intervals reverse graph pred : Nat}
    {source target parent : Int} {dictionary : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionWholeRun tree children intervals reverse graph pred source target before after)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some dictionary)
    (parentRead : readSubscript before.heap dictionary (.integer target) = some (.integer parent))
    (nonTree : parent ≠ source) :
    ∀ key : Int,
      readSubscript after.heap (.reference children) (.integer key) =
        readSubscript before.heap (.reference children) (.integer key) ∧
      readSubscript after.heap (.reference intervals) (.integer key) =
        readSubscript before.heap (.reference intervals) (.integer key) := by
  have frame := sourceDeletionWhole_nonTree_existingFrame storage run parentField parentRead nonTree
  obtain ⟨childObject, childTyped⟩ := storage.core.live children .childDictionary
    (childRegistry_dictionaryOwned storage.core.children)
  obtain ⟨clock⟩ := storage.core.clock
  have intervalOwned : before.owners intervals = some .intervalDictionary := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalOwned
  obtain ⟨intervalObject, intervalTyped⟩ := storage.core.live intervals .intervalDictionary intervalOwned
  exact fun key => ⟨existingObjects_subscript frame childTyped (.integer key),
    existingObjects_subscript frame intervalTyped (.integer key)⟩

private theorem registration_storage {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {vertices final : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (history : SourceDfsRegistrationHistory tree children intervals reverse before vertices after final) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  induction history with
  | done => exact storage
  | add call tail ih => exact ih (sourceAddNodeDfs_maintained storage call)

theorem sourceInitDfs_registrationNonTree_outerReads {heap : Heap}
    {constructed before after : OwnedHeap} {layout : TreeConstructorLayout}
    {graph cell intervals reverse pred : Nat} {vertices : List Int} {source target parent : Int}
    (reads : NativeGraphInputReads heap graph)
    (seed : SourceInitDfsRun layout cell intervals reverse (taggedNativeGraph heap graph) constructed)
    (registrations : SourceDfsRegistrationHistory layout.tree layout.successors intervals reverse
      constructed [] before vertices)
    (parentRead : readSubscript before.heap (.reference layout.parents) (.integer target) = some (.integer parent))
    (nonTree : parent ≠ source)
    (deletion : SourceDeletionWholeRun layout.tree layout.successors intervals reverse graph pred source target before after) :
    readAttribute after.heap (.reference layout.tree) "succ" = some (.reference layout.successors) ∧
    readAttribute after.heap (.reference layout.tree) "pred" = some (.reference layout.parents) ∧
    (∃ entries order, after.heap layout.parents = some (.dictionary entries order)) ∧
    (∀ key : Int, key = 0 ∨ key ∈ vertices → ∃ address,
      readSubscript after.heap (.reference layout.successors) (.integer key) = some (.reference address)) ∧
    (∀ key : Int, key = 0 ∨ key ∈ vertices → ∃ address,
      readSubscript after.heap (.reference intervals) (.integer key) = some (.reference address)) := by
  have storage := registration_storage (sourceInitDfs_maintained reads seed) registrations
  obtain ⟨childField, parentField, parentTyped, childRows, intervalRows⟩ :=
    sourceInitDfs_registrationOuterReads reads seed registrations
  have frame := sourceDeletionWhole_nonTree_existingFrame storage deletion parentField parentRead nonTree
  have rows := sourceDeletionWhole_nonTree_rowReads storage deletion parentField parentRead nonTree
  obtain ⟨treeObject, treeTyped⟩ := storage.core.live layout.tree .treeAttributes storage.core.fields.owned
  refine ⟨(existingObjects_attribute frame treeTyped "succ").trans childField,
    (existingObjects_attribute frame treeTyped "pred").trans parentField, ?_, ?_, ?_⟩
  · obtain ⟨entries, order, typed⟩ := parentTyped
    exact ⟨entries, order, (frame _ _ typed).trans typed⟩
  · intro key member
    obtain ⟨address, lookup⟩ := childRows key member
    exact ⟨address, (rows key).1.trans lookup⟩
  · intro key member
    obtain ⟨address, lookup⟩ := intervalRows key member
    exact ⟨address, (rows key).2.trans lookup⟩

end LNF.Reducible.DfsD3
