module

public import LNF.Reducible.SourceWholeRebuildScopedPayloads
import LNF.Reducible.SourceRebuildChildParentRows

public section

/-! Reachable child-cell freshness is an address-domain obligation. Occupancy
    is used only to transport the actual allocator's freshness to the input
    heap; child dictionary writes are followed explicitly. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceHeapOccupancyExtension (baseline current : Heap) : Prop :=
  ∀ address, baseline address ≠ none → current address ≠ none

@[expose] def SourceRebuildChildCellFreshDomain (baseline heap : Heap) (children : Nat) : Prop :=
  ∀ node cell, readSubscript heap (.reference children) (.integer node) = some (.reference cell) →
    baseline cell = none

theorem sourceHeapOccupancyExtension_refl (heap : Heap) : SourceHeapOccupancyExtension heap heap := by
  intro address occupied
  exact occupied

theorem sourceHeapOccupancyExtension_allocate {baseline : Heap} {before after : OwnedHeap}
    {address : Nat} {role : StorageRole} {object : Object}
    (extension : SourceHeapOccupancyExtension baseline before.heap)
    (run : allocateOwned before address role object = some after) :
    SourceHeapOccupancyExtension baseline after.heap := by
  intro cell occupied
  cases typed : before.heap cell with
  | none => exact False.elim (extension cell occupied typed)
  | some value =>
    rw [(allocateOwned_existingObjects run cell value typed).trans typed]
    simp

theorem sourceHeapOccupancyExtension_replace {baseline heap : Heap} {address : Nat} {object : Object}
    (extension : SourceHeapOccupancyExtension baseline heap) :
    SourceHeapOccupancyExtension baseline (replaceObject heap address object) := by
  intro cell occupied
  by_cases same : cell = address
  · simp [replaceObject,same]
  · rw [replaceObject_other _ _ _ _ same]
    exact extension cell occupied

theorem sourceHeapOccupancyExtension_attribute {baseline : Heap} {before after : OwnedHeap}
    {tree : Nat} {name : String} {value : Value}
    (extension : SourceHeapOccupancyExtension baseline before.heap)
    (run : ownedTreeAttributeAssign before tree name value = some after) :
    SourceHeapOccupancyExtension baseline after.heap := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases typed : before.heap tree <;> simp [treeAttributeAssign,typed] at actual
  rename_i object
  cases object <;> simp at actual
  rw [treeAttributeAssign_result typed (ownedTreeAttributeAssign_heapRun run)]
  exact sourceHeapOccupancyExtension_replace extension

theorem sourceHeapOccupancyExtension_fresh {baseline : Heap} {before after : OwnedHeap}
    {address : Nat} {role : StorageRole} {object : Object}
    (extension : SourceHeapOccupancyExtension baseline before.heap)
    (run : allocateOwned before address role object = some after) : baseline address = none := by
  by_cases empty : baseline address = none
  · exact empty
  · exact False.elim (extension address empty (allocateOwned_fresh run))

theorem sourceTreeConstructor_childCellFreshDomain {baseline : Heap} {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool}
    (extension : SourceHeapOccupancyExtension baseline before.heap)
    (run : SourceTreeConstructorRun layout root check depth before after) :
    SourceRebuildChildCellFreshDomain baseline after.heap layout.successors := by
  have payloads := sourceTreeConstructor_payloads run
  have fresh : baseline layout.rootCell = none := by
    cases run with
    | create allocateSelf virtualRoot childRhs parentRhs successorField parentField level checkField depthField rootList rootField =>
      have selfExtension := sourceHeapOccupancyExtension_allocate extension allocateSelf
      have rootedExtension := sourceHeapOccupancyExtension_attribute selfExtension virtualRoot
      cases childRhs with
      | create list dict => exact sourceHeapOccupancyExtension_fresh rootedExtension list
  intro node cell read
  by_cases same : node = root
  · have equal : layout.rootCell = cell := by
      simpa [readSubscript,payloads.2.1,same] using read
    simpa only [← equal] using fresh
  · simp [readSubscript,payloads.2.1,same] at read

theorem sourceTreeAddNode_childCellFreshDomain {baseline : Heap} {before after : OwnedHeap}
    {tree children intervals reverse graph cell : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (extension : SourceHeapOccupancyExtension baseline before.heap)
    (domain : SourceRebuildChildCellFreshDomain baseline before.heap children)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    SourceRebuildChildCellFreshDomain baseline after.heap children := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    obtain ⟨address,entries,order,reference,typed,owned⟩ := storage.core.children.dictionary
    have same : address = children := Value.reference.inj reference.symm
    subst address
    have allocatedTyped := (allocateOwned_existingObjects allocate _ _ typed).trans typed
    have childTyped := dictionaryWrite_dictionary _ _ children entries order node (.reference cell) allocatedTyped childAssign
    have stored : OwnedArrayStoreRun before (.reference children) node cell (.childList node) [] ⟨childHeap,allocated.owners⟩ := .store allocate childAssign
    have current := maintainedStorage_childStore storage stored
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) current.core.fields (by decide) parentField
    have childrenOwned := childRegistry_dictionaryOwned current.core.children
    have parentFrame := dictionaryWrite_other_owner_frame parentOwned childrenOwned (by decide) parentAssign
    have parentTyped := parentFrame.trans childTyped
    have appendFrame := arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) children _ _ parentTyped
    intro candidate target read
    have currentRead : readSubscript childHeap (.reference children) (.integer candidate) = some (.reference target) := by
      simpa only [readSubscript,appendFrame,parentFrame] using read
    by_cases equal : candidate = node
    · have targetEqual : cell = target := by simpa [readSubscript,childTyped,equal] using currentRead
      rw [← targetEqual]
      exact sourceHeapOccupancyExtension_fresh extension allocate
    · have prior : readSubscript before.heap (.reference children) (.integer candidate) = some (.reference target) := by
        simpa [readSubscript,childTyped,typed,equal] using currentRead
      exact domain candidate target prior

end LNF.Reducible.DfsD3
