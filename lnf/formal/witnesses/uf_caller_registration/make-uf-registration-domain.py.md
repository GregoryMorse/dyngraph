import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s='''import LNF.Reducible.SourceUfCaptureAddNodeRestore

/-! Finite native domain needed to execute both endpoint registrations. Every
    current registry/owner is derived from the actual first add_node. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem attribute_storage {before after : OwnedHeap}
    {tree children intervals reverse graph address token : Nat} {name : String} {value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners address = some (.privateStorage token))
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (run : ownedTreeAttributeAssign before address name value = some after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases typed : before.heap address <;> simp [treeAttributeAssign,typed] at actual
  rename_i object
  cases object <;> simp at actual
  rename_i entries order
  have frame : RoleHeapFrame before.owners before.heap after.heap (.privateStorage token) := by
    rw [← actual]
    exact replaceOwned_roleFrame _ owned
  have owners := ownedTreeAttributeAssign_owners run
  have treeFrame := frame tree .treeAttributes storage.core.fields.owned (by simp)
  obtain ⟨clock⟩ := storage.core.clock
  have current : MaintainedBackendStorage ⟨after.heap,before.owners⟩ tree children intervals reverse graph :=
    ⟨⟨by simpa only [owners] using ownedTreeAttributeAssign_live storage.core.live run,
      treeFieldRegistry_heapFrame storage.core.fields treeFrame,
      childRegistry_afterRole storage.core.children frame (by simp) (by intro key; simp),
      ⟨timestampStorage_afterRoleFrame clock frame (by simp)⟩⟩,
      graphRegistry_roleFrame storage.graph frame
        (by simpa [graphDictionaryRole] using Ne.symm notGraph)
        (by simpa [graphSuccessorRole] using Ne.symm notSet)⟩
  have state : (⟨after.heap,before.owners⟩ : OwnedHeap) = after := by
    cases after
    simp_all only [OwnedHeap.mk.injEq,true_and]
  exact state ▸ current

private theorem makeSet_storage {before after : OwnedHeap}
    {tree children intervals reverse graph lp forest : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (forestRead : sourceOfflineDsuForest before.heap lp = some forest)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (run : SourceUfMakeSetRun lp node before after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  cases run with
  | present => exact storage
  | @insert item forest made written beforeRead absent makeItem actualRead write =>
    have same := Option.some.inj (beforeRead.symm.trans forestRead)
    subst forest
    have itemHistory := makeItem
    cases makeItem with
    | item allocate value parent rank =>
      have initial := maintainedStorage_allocate storage allocate
      have itemOwned := (allocateOwned_new_role allocate).1
      have s1 := attribute_storage initial itemOwned (by decide) (by decide) value
      have o1 : _ := by simpa only [ownedTreeAttributeAssign_owners value] using itemOwned
      have s2 := attribute_storage s1 o1 (by decide) (by decide) parent
      have o2 : _ := by simpa only [ownedTreeAttributeAssign_owners parent] using o1
      have s3 := attribute_storage s2 o2 (by decide) (by decide) rank
      obtain ⟨entries,order,typed⟩ := dictionaryWrite_beforeType write
      exact maintainedStorage_otherWrite s3 typed
        ((sourceOfflineDsuItemRun_oldOwners storage.core.live itemHistory _ _ forestOwned).trans forestOwned)
        (.auxiliary (by decide) (by decide)) write

theorem sourceUfAddNode_registrationMemory {before after : OwnedHeap}
    {self successors predecessors tree children intervals reverse parents types lp forest token : Nat}
    {node : Int} {parentRole typeRole : StorageRole}
    {attrs : String → Option Value} {attrOrder : List String}
    (storage : MaintainedBackendStorage before tree children intervals reverse successors)
    (predRegistry : GraphCellRegistry before predecessors)
    (parentOwned : before.owners parents = some parentRole)
    (typeOwned : before.owners types = some typeRole)
    (selfOwned : before.owners self = some (.privateStorage token))
    (parentAllowed : MaintainedAuxiliaryRole parentRole) (typeAllowed : MaintainedAuxiliaryRole typeRole)
    (notGraph : token ≠ 5) (notSet : token ≠ 6)
    (lpTyped : before.heap lp = some (.attributes attrs attrOrder))
    (different : lp ≠ self)
    (forestRead : sourceOfflineDsuForest before.heap lp = some forest)
    (forestOwned : before.owners forest = some (.privateStorage 72))
    (run : SourceUfAddNodeRun self successors predecessors tree children intervals reverse parents types lp node before after) :
    MaintainedBackendStorage after tree children intervals reverse successors ∧
    GraphCellRegistry after predecessors ∧ after.heap lp = before.heap lp ∧
    (∀ address role, before.owners address = some role → after.owners address = some role) := by
  cases run with
  | add succRead succ predRead pred treeRead intervalRead reverseRead dfs loops lpRead makeSet work =>
    have s1 := maintainedStorage_graphStore storage succ
    have p1 := sourceGraphCellStore_otherRegistry storage.core.live predRegistry succ
    have p2 := maintainedStorage_graphStore (show MaintainedBackendStorage _ tree children intervals reverse predecessors from ⟨s1.core,p1⟩) pred
    have s2 := sourceUfGraphStore_otherMaintained s1 p1 pred
    have h3 := sourceAddNodeDfs_history s2 dfs
    have s3 := maintainedHistory_projection s2 h3
    have p3 := maintainedHistory_projection p2 (sourceAddNodeDfs_history p2 dfs)
    have o1 := (sourceGraphCellStore_liveOwners storage.core.live succ).2
    have o2 := (sourceGraphCellStore_liveOwners s1.core.live pred).2
    have o3 : ∀ address role, before.owners address = some role → _ :=
      fun address role owned => maintainedHistory_oldOwners s2 h3 address role (o2 address role (o1 address role owned))
    have a1 := graphCellStore_attributeFrame lpTyped succ
    have a2 := graphCellStore_attributeFrame (a1.trans lpTyped) pred
    have a3 := maintainedHistory_anyAttributeFrame (a2.trans (a1.trans lpTyped)) h3
    have oldLp := a3.trans (a2.trans a1)
    cases loops with
    | @assign parentHeap typeHeap parentRead parentWrite typeRead typeWrite =>
      obtain ⟨parentEntries,parentOrder,parentTyped⟩ := dictionaryWrite_beforeType parentWrite
      have s4 := maintainedStorage_otherWrite s3 parentTyped (o3 _ _ parentOwned) parentAllowed parentWrite
      have p4 := maintainedStorage_otherWrite p3 parentTyped (o3 _ _ parentOwned) parentAllowed parentWrite
      obtain ⟨typeEntries,typeOrder,typeTyped⟩ := dictionaryWrite_beforeType typeWrite
      have s5 := maintainedStorage_otherWrite s4 typeTyped (o3 _ _ typeOwned) typeAllowed typeWrite
      have p5 := maintainedStorage_otherWrite p4 typeTyped (o3 _ _ typeOwned) typeAllowed typeWrite
      have a4 := dictionaryMutation_attributeObjectFrame (oldLp.trans lpTyped) (dictionaryWrite_dictionaryMutation parentWrite)
      have a5 := dictionaryMutation_attributeObjectFrame (a4.trans (oldLp.trans lpTyped)) (dictionaryWrite_dictionaryMutation typeWrite)
      have lpFrame := a5.trans (a4.trans oldLp)
      have currentForest : sourceOfflineDsuForest _ lp = some forest := by
        simpa only [sourceOfflineDsuForest,readAttribute,lpFrame] using forestRead
      have s6 := makeSet_storage s5 currentForest (o3 _ _ forestOwned) makeSet
      have p6 := makeSet_storage p5 currentForest (o3 _ _ forestOwned) makeSet
      have a6 := sourceUfMakeSetRun_attributeFrame (lpFrame.trans lpTyped) makeSet
      have o6 : ∀ address role, before.owners address = some role → _ :=
        fun address role owned => sourceUfMakeSetRun_oldOwners s5.core.live makeSet address role (o3 address role owned)
      cases work with
      | increment read write =>
        have s7 := attribute_storage s6 (o6 _ _ selfOwned) notGraph notSet write
        have p7 := attribute_storage p6 (o6 _ _ selfOwned) notGraph notSet write
        exact ⟨s7,p7.graph,(ufAttributeAssign_other different write).trans (a6.trans lpFrame),
          fun address role owned => by simpa only [ownedTreeAttributeAssign_owners write] using o6 address role owned⟩

end LNF.Reducible.DfsD3
'''
Path('lnf/formal/LNF/Reducible/SourceUfRegistrationDomain.lean').write_text(s)
