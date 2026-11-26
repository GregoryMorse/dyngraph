module

public import LNF.Reducible.SourceDfsTreeFieldRegistry
public import LNF.Reducible.SourceDfsChildConstruction

public section

/-! Literal empty Tree constructor prefix, used by do_dfs/init_dfs. The class
    call creates fresh self, then __init__ builds succ/pred, optional level,
    flags and separate root_succ. Every pointer field role is an output.
    Later optional initializer loops and maintained history remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure TreeConstructorLayout where
  tree : Nat
  rootCell : Nat
  successors : Nat
  parents : Nat
  levels : Nat
  rootChildren : Nat

inductive TreeOptionalLevelRun (tree levels : Nat) (root : Int) : Bool → OwnedHeap → OwnedHeap → Prop where
  | disabled (state : OwnedHeap) : TreeOptionalLevelRun tree levels root false state state
  | enabled {before allocated after : OwnedHeap}
      (allocate : allocateOwned before levels .levelDictionary
        (.dictionary (fun key => if key = root then some (.integer 0) else none) [root]) = some allocated)
      (assign : ownedTreeAttributeAssign allocated tree "level" (.reference levels) = some after) :
      TreeOptionalLevelRun tree levels root true before after

theorem treeOptionalLevel_registry {before after : OwnedHeap} {tree levels : Nat} {root : Int} {depth : Bool}
    (live : StorageLive before) (registry : TreeFieldRegistry before tree)
    (run : TreeOptionalLevelRun tree levels root depth before after) : TreeFieldRegistry after tree ∧ StorageLive after := by
  cases run with
  | disabled => exact ⟨registry, live⟩
  | enabled allocate assign =>
    have allocatedLive := allocateOwned_live live allocate
    have allocatedRegistry := treeFieldRegistry_allocate live registry allocate
    exact ⟨treeFieldRegistry_pointer allocatedRegistry (by decide) (allocateOwned_new_role allocate).1 assign,
      ownedTreeAttributeAssign_live allocatedLive assign⟩

inductive SourceTreeConstructorRun (layout : TreeConstructorLayout) (root : Int) (check depth : Bool)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | create {self rooted children parented succeeded predicated leveled checked flagged listed after : OwnedHeap}
      (allocateSelf : allocateOwned before layout.tree .treeAttributes (.attributes (fun _ => none) []) = some self)
      (virtualRoot : ownedTreeAttributeAssign self layout.tree "virtual_root" (.integer root) = some rooted)
      (childRhs : RootChildDictionaryRun rooted root layout.rootCell layout.successors children)
      (parentRhs : allocateOwned children layout.parents .parentDictionary
        (.dictionary (fun key => if key = root then some .none else none) [root]) = some parented)
      (successorField : ownedTreeAttributeAssign parented layout.tree "succ" (.reference layout.successors) = some succeeded)
      (parentField : ownedTreeAttributeAssign succeeded layout.tree "pred" (.reference layout.parents) = some predicated)
      (level : TreeOptionalLevelRun layout.tree layout.levels root depth predicated leveled)
      (checkField : ownedTreeAttributeAssign leveled layout.tree "check_validity" (.boolean check) = some checked)
      (depthField : ownedTreeAttributeAssign checked layout.tree "use_depth" (.boolean depth) = some flagged)
      (rootList : allocateOwned flagged layout.rootChildren .rootChildren (.array []) = some listed)
      (rootField : ownedTreeAttributeAssign listed layout.tree "root_succ" (.reference layout.rootChildren) = some after) :
      SourceTreeConstructorRun layout root check depth before after

theorem sourceTreeConstructor_registry {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} (live : StorageLive before)
    (run : SourceTreeConstructorRun layout root check depth before after) :
    TreeFieldRegistry after layout.tree ∧ StorageLive after := by
  cases run with
  | @create self rooted children parented succeeded predicated leveled checked flagged listed _ allocateSelf virtualRoot childRhs parentRhs successorField parentField level checkField depthField rootList rootField =>
    have selfLive := allocateOwned_live live allocateSelf
    have selfRegistry := treeFieldRegistry_empty allocateSelf
    have rootedLive := ownedTreeAttributeAssign_live selfLive virtualRoot
    have rootedRegistry := treeFieldRegistry_scalar selfRegistry (by decide) virtualRoot
    have childrenLive : StorageLive children := (rootChildDictionary_registry rootedLive childRhs).2
    have childrenRegistry : TreeFieldRegistry children layout.tree := by
      cases childRhs with
      | create list dict =>
        exact treeFieldRegistry_allocate (allocateOwned_live rootedLive list)
          (treeFieldRegistry_allocate rootedLive rootedRegistry list) dict
    have successorOwner : children.owners layout.successors = some .childDictionary := by
      cases childRhs with
      | create list dict => exact (allocateOwned_new_role dict).1
    have parentedLive := allocateOwned_live childrenLive parentRhs
    have parentedRegistry := treeFieldRegistry_allocate childrenLive childrenRegistry parentRhs
    have parentedSucc := (allocateOwned_old_frame childrenLive successorOwner parentRhs).2.trans successorOwner
    have succeededLive := ownedTreeAttributeAssign_live parentedLive successorField
    have succeededRegistry := treeFieldRegistry_pointer parentedRegistry (by decide) parentedSucc successorField
    have succeededParent : succeeded.owners layout.parents = some .parentDictionary := by
      rw [ownedTreeAttributeAssign_owners successorField]
      exact (allocateOwned_new_role parentRhs).1
    have predicatedLive := ownedTreeAttributeAssign_live succeededLive parentField
    have predicatedRegistry := treeFieldRegistry_pointer succeededRegistry (by decide) succeededParent parentField
    obtain ⟨leveledRegistry, leveledLive⟩ := treeOptionalLevel_registry predicatedLive predicatedRegistry level
    have checkedLive := ownedTreeAttributeAssign_live leveledLive checkField
    have checkedRegistry := treeFieldRegistry_scalar leveledRegistry (by decide) checkField
    have flaggedLive := ownedTreeAttributeAssign_live checkedLive depthField
    have flaggedRegistry := treeFieldRegistry_scalar checkedRegistry (by decide) depthField
    have listedLive := allocateOwned_live flaggedLive rootList
    have listedRegistry := treeFieldRegistry_allocate flaggedLive flaggedRegistry rootList
    exact ⟨treeFieldRegistry_pointer listedRegistry (by decide) (allocateOwned_new_role rootList).1 rootField,
      ownedTreeAttributeAssign_live listedLive rootField⟩

theorem sourceTreeConstructor_noOwnerCertificate {heap : Heap} {after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool}
    (run : SourceTreeConstructorRun layout root check depth (unownedHeap heap) after) :
    TreeFieldRegistry after layout.tree ∧ StorageLive after :=
  sourceTreeConstructor_registry (storageLive_unowned heap) run

universe u
variable {N : Type u}

theorem sourceTreeConstructor_fromGraphInput {heap : Heap} {graphLayout : GraphSourceLayout N}
    {graphRoot : N} {successors : N → List N} {after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool}
    (reads : GraphInputReads heap graphLayout graphRoot successors)
    (run : SourceTreeConstructorRun layout root check depth (taggedGraphInput heap graphLayout graphRoot) after) :
    TreeFieldRegistry after layout.tree ∧ StorageLive after :=
  sourceTreeConstructor_registry (graphInput_tags_constructed reads).1 run

end LNF.Reducible.DfsD3
