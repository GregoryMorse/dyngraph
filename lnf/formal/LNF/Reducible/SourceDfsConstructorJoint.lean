module

public import LNF.Reducible.SourceDfsTreeFieldHistory
import LNF.Reducible.SourceDfsClockConstruction

public section

/-! SAME constructor heap: Tree fields, freshly-created child registry, graph
    argument frames and live storage are derived together. Clock construction
    will extend this result; no separately chosen after-storage is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem treeAttribute_privateFrame {before after : OwnedHeap} {tree : Nat} {name : String} {value : Value}
    (live : StorageLive before) (owned : before.owners tree = some .treeAttributes)
    (run : ownedTreeAttributeAssign before tree name value = some after) : PrivateStorageFrame before after := by
  have frame := ownedTreeAttributeAssign_roleFrame live owned run
  have owners := ownedTreeAttributeAssign_owners run
  intro address token old
  exact ⟨frame address (.privateStorage token) old (by simp), by rw [owners]⟩

theorem treeAttribute_childRegistry {before after : OwnedHeap} {tree : Nat} {name : String} {value receiver : Value}
    (live : StorageLive before) (owned : before.owners tree = some .treeAttributes)
    (registry : ChildCellRegistry before receiver)
    (run : ownedTreeAttributeAssign before tree name value = some after) : ChildCellRegistry after receiver := by
  have frame := ownedTreeAttributeAssign_roleFrame live owned run
  have owners := ownedTreeAttributeAssign_owners run
  obtain ⟨dictionary, entries, order, equal, typed, dictionaryOwned⟩ := registry.dictionary
  have dictFrame := frame dictionary .childDictionary dictionaryOwned (by simp)
  refine ⟨⟨dictionary, entries, order, equal, dictFrame.trans typed, by simpa [owners] using dictionaryOwned⟩, ?_⟩
  intro node value read
  have oldRead : readSubscript before.heap receiver (.integer node) = some value := by
    simpa only [equal, readSubscript, dictFrame] using read
  obtain ⟨address, values, reference, cellOwned, array⟩ := registry.cells node value oldRead
  exact ⟨address, values, reference, by simpa [owners] using cellOwned,
    (frame address (.childList node) cellOwned (by simp)).trans array⟩

theorem rootChildDictionary_privateFrame {before after : OwnedHeap} {root : Int} {cell dictionary : Nat}
    (live : StorageLive before) (run : RootChildDictionaryRun before root cell dictionary after) :
    PrivateStorageFrame before after := by
  cases run with
  | create list dict =>
    exact privateStorageFrame_trans (privateStorageFrame_allocation live list)
      (privateStorageFrame_allocation (allocateOwned_live live list) dict)

theorem treeOptionalLevel_joint {before after : OwnedHeap} {tree levels : Nat} {root : Int} {depth : Bool} {receiver : Value}
    (live : StorageLive before) (fields : TreeFieldRegistry before tree) (children : ChildCellRegistry before receiver)
    (run : TreeOptionalLevelRun tree levels root depth before after) :
    TreeFieldRegistry after tree ∧ StorageLive after ∧ ChildCellRegistry after receiver ∧ PrivateStorageFrame before after := by
  cases run with
  | disabled => exact ⟨fields, live, children, by intro address token owned; exact ⟨rfl, rfl⟩⟩
  | enabled allocate assign =>
    have allocatedLive := allocateOwned_live live allocate
    have allocatedFields := treeFieldRegistry_allocate live fields allocate
    have allocatedChildren := childRegistry_afterAllocation live children allocate
    exact ⟨treeFieldRegistry_pointer allocatedFields (by decide) (allocateOwned_new_role allocate).1 assign,
      ownedTreeAttributeAssign_live allocatedLive assign,
      treeAttribute_childRegistry allocatedLive allocatedFields.owned allocatedChildren assign,
      privateStorageFrame_trans (privateStorageFrame_allocation live allocate)
        (treeAttribute_privateFrame allocatedLive allocatedFields.owned assign)⟩

theorem sourceTreeConstructor_joint {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} (live : StorageLive before)
    (run : SourceTreeConstructorRun layout root check depth before after) :
    TreeFieldRegistry after layout.tree ∧ StorageLive after ∧
      ChildCellRegistry after (.reference layout.successors) ∧ PrivateStorageFrame before after := by
  cases run with
  | @create self rooted children parented succeeded predicated leveled checked flagged listed _ allocateSelf virtualRoot childRhs parentRhs successorField parentField level checkField depthField rootList rootField =>
    have selfLive := allocateOwned_live live allocateSelf
    have selfFields := treeFieldRegistry_empty allocateSelf
    have rootedLive := ownedTreeAttributeAssign_live selfLive virtualRoot
    have rootedFields := treeFieldRegistry_scalar selfFields (by decide) virtualRoot
    have rootedFrame := privateStorageFrame_trans (privateStorageFrame_allocation live allocateSelf)
      (treeAttribute_privateFrame selfLive selfFields.owned virtualRoot)
    obtain ⟨childRegistry, childLive⟩ := rootChildDictionary_registry rootedLive childRhs
    have childFields : TreeFieldRegistry children layout.tree := by
      cases childRhs with
      | create list dict =>
        exact treeFieldRegistry_allocate (allocateOwned_live rootedLive list)
          (treeFieldRegistry_allocate rootedLive rootedFields list) dict
    have childFrame := privateStorageFrame_trans rootedFrame (rootChildDictionary_privateFrame rootedLive childRhs)
    have successorOwner : children.owners layout.successors = some .childDictionary := by
      cases childRhs with
      | create list dict => exact (allocateOwned_new_role dict).1
    have parentedLive := allocateOwned_live childLive parentRhs
    have parentedFields := treeFieldRegistry_allocate childLive childFields parentRhs
    have parentedChildren := childRegistry_afterAllocation childLive childRegistry parentRhs
    have parentedFrame := privateStorageFrame_trans childFrame (privateStorageFrame_allocation childLive parentRhs)
    have parentedSucc := (allocateOwned_old_frame childLive successorOwner parentRhs).2.trans successorOwner
    have succeededLive := ownedTreeAttributeAssign_live parentedLive successorField
    have succeededFields := treeFieldRegistry_pointer parentedFields (by decide) parentedSucc successorField
    have succeededChildren := treeAttribute_childRegistry parentedLive parentedFields.owned parentedChildren successorField
    have succeededFrame := privateStorageFrame_trans parentedFrame (treeAttribute_privateFrame parentedLive parentedFields.owned successorField)
    have succeededParent : succeeded.owners layout.parents = some .parentDictionary := by
      rw [ownedTreeAttributeAssign_owners successorField]
      exact (allocateOwned_new_role parentRhs).1
    have predicatedLive := ownedTreeAttributeAssign_live succeededLive parentField
    have predicatedFields := treeFieldRegistry_pointer succeededFields (by decide) succeededParent parentField
    have predicatedChildren := treeAttribute_childRegistry succeededLive succeededFields.owned succeededChildren parentField
    have predicatedFrame := privateStorageFrame_trans succeededFrame (treeAttribute_privateFrame succeededLive succeededFields.owned parentField)
    obtain ⟨levelFields, levelLive, levelChildren, levelFrame⟩ := treeOptionalLevel_joint predicatedLive predicatedFields predicatedChildren level
    have leveledFrame := privateStorageFrame_trans predicatedFrame levelFrame
    have checkedLive := ownedTreeAttributeAssign_live levelLive checkField
    have checkedFields := treeFieldRegistry_scalar levelFields (by decide) checkField
    have checkedChildren := treeAttribute_childRegistry levelLive levelFields.owned levelChildren checkField
    have checkedFrame := privateStorageFrame_trans leveledFrame (treeAttribute_privateFrame levelLive levelFields.owned checkField)
    have flaggedLive := ownedTreeAttributeAssign_live checkedLive depthField
    have flaggedFields := treeFieldRegistry_scalar checkedFields (by decide) depthField
    have flaggedChildren := treeAttribute_childRegistry checkedLive checkedFields.owned checkedChildren depthField
    have flaggedFrame := privateStorageFrame_trans checkedFrame (treeAttribute_privateFrame checkedLive checkedFields.owned depthField)
    have listedLive := allocateOwned_live flaggedLive rootList
    have listedFields := treeFieldRegistry_allocate flaggedLive flaggedFields rootList
    have listedChildren := childRegistry_afterAllocation flaggedLive flaggedChildren rootList
    have listedFrame := privateStorageFrame_trans flaggedFrame (privateStorageFrame_allocation flaggedLive rootList)
    exact ⟨treeFieldRegistry_pointer listedFields (by decide) (allocateOwned_new_role rootList).1 rootField,
      ownedTreeAttributeAssign_live listedLive rootField,
      treeAttribute_childRegistry listedLive listedFields.owned listedChildren rootField,
      privateStorageFrame_trans listedFrame (treeAttribute_privateFrame listedLive listedFields.owned rootField)⟩

universe u
variable {N : Type u}

theorem sourceTreeConstructor_graphJoint {heap : Heap} {graphLayout : GraphSourceLayout N} {graphRoot : N}
    {successors : N → List N} {after : OwnedHeap} {layout : TreeConstructorLayout} {root : Int} {check depth : Bool}
    (reads : GraphInputReads heap graphLayout graphRoot successors)
    (run : SourceTreeConstructorRun layout root check depth (taggedGraphInput heap graphLayout graphRoot) after) :
    TreeFieldRegistry after layout.tree ∧ StorageLive after ∧ ChildCellRegistry after (.reference layout.successors) ∧
      GraphSourceMemory after graphLayout graphRoot successors := by
  obtain ⟨live, graph⟩ := graphInput_tags_constructed reads
  obtain ⟨fields, finalLive, children, frame⟩ := sourceTreeConstructor_joint live run
  exact ⟨fields, finalLive, children, graphSource_afterFrame graph frame⟩

end LNF.Reducible.DfsD3
