module

public import LNF.Reducible.SourceUfFallbackSequenceMemory
import LNF.Reducible.SourceRebuildOldTreeAttributes

public section

/-! Existing owned native attributes outside the caller survive rebuild and
    interrupted sweep. This is the original lp receiver dependency, with native
    address separation and no desired AFTER observation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private def PointFrame (before after : OwnedHeap) (address : Nat) : Prop :=
  after.heap address = before.heap address ∧ after.owners address = before.owners address

private theorem point_trans {a b c : OwnedHeap} {address : Nat}
    (first : PointFrame a b address) (last : PointFrame b c address) : PointFrame a c address :=
  ⟨last.1.trans first.1,last.2.trans first.2⟩

private theorem assign_point {before after : OwnedHeap} {tree address : Nat}
    {name : String} {value : Value} (different : address ≠ tree)
    (run : ownedTreeAttributeAssign before tree name value = some after) :
    PointFrame before after address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases typed : before.heap tree <;> simp [treeAttributeAssign,typed] at actual
  rename_i object
  cases object <;> simp at actual
  exact ⟨treeAttributeAssign_other typed (ownedTreeAttributeAssign_heapRun run) different,
    by rw [ownedTreeAttributeAssign_owners run]⟩

theorem sourceUfRebuild_existingAttributeFrame {before after : OwnedHeap}
    {layout : TreeConstructorLayout}
    {self graph sources allsources stack visited intervals reverse address : Nat}
    {role : StorageRole} {order : Option Nat} {entries : String → Option Value} {attributeOrder : List String}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (typed : before.heap address = some (.attributes entries attributeOrder))
    (owned : before.owners address = some role)
    (different : address ≠ self)
    (run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  cases run with
  | rebuild rootRead rootList graphRead setup seed loop returnTuple unpack treeLocal intervalLocal reverseLocal treeWrite intervalWrite reverseWrite =>
    have allocationFrame := allocateOwned_old_frame live owned rootList
    have dfs : SourceWholeRebuildRun _ _ _ _ _ _ _ _ _ _ _ := .rebuild setup seed loop returnTuple
    have dfsFrame := sourceWholeRebuild_existingAttributeFrame (allocateOwned_live live rootList)
      (graphRegistry_allocate live registry rootList) (allocationFrame.1.trans typed)
      (allocationFrame.2.trans owned) dfs
    exact point_trans (point_trans allocationFrame dfsFrame)
      (point_trans (point_trans (assign_point different treeWrite)
        (assign_point different intervalWrite)) (assign_point different reverseWrite))

theorem sourceUfFallbackFailure_existingAttributeFrame {before after : OwnedHeap}
    {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest address token : Nat}
    {role : StorageRole} {mode : Option Nat} {entries : String → Option Value} {order : List String}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (typed : before.heap address = some (.attributes entries order))
    (owned : before.owners address = some role)
    (different : address ≠ self)
    (callerOwned : before.owners self = some (.privateStorage token))
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse
      parents types lp forest mode before after) :
    after.heap address = before.heap address ∧ after.owners address = some role := by
  cases run with
  | failure dfs evaluated sweep =>
    have first := sourceUfRebuild_existingAttributeFrame live registry typed owned different dfs
    have storage := sourceUfRebuild_dfsStorage live registry callerOwned dfs
    have memory := (sourceUfSweep_traversalMemory storage.1.core.live sweep).1
    exact ⟨(memory.objects _ _ (first.1.trans typed)).trans first.1,
      memory.owners _ _ (first.2.trans owned)⟩


end LNF.Reducible.DfsD3
