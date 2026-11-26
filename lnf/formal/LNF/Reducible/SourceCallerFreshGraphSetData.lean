module

public import LNF.Reducible.SourceCallerTwoFreshSnapshotRecovery

public section

/-! Actual fresh graph-set contents and every-old-set protection. Dictionary
    allocation/store/delete and complete DFS/LNF tails derive all frames. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem dictionaryMutation_setObjectFrame {before after : Heap} {address : Nat} {values : List Value}
    (typed : before address = some (.set values)) (run : DictionaryMutation before after) : after address = before address := by
  cases run with
  | @change target entries next order nextOrder dictionary =>
    exact replaceObject_other _ _ _ _ (by intro same; rw [same,dictionary] at typed; cases typed)

theorem sourceGraphCellStore_setData {before after : OwnedHeap} {dictionary cell : Nat} {node : Int} {values : List Value}
    (run : SourceGraphCellStoreRun dictionary node cell values before after) :
    readSubscript after.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      after.heap cell = some (.set values) ∧ after.owners cell = some graphSuccessorRole := by
  cases run with
  | store allocate assign =>
    have created := allocateOwned_new_role allocate
    exact ⟨dictionaryWrite_read assign,(dictionaryMutation_setObjectFrame created.2 (dictionaryWrite_dictionaryMutation assign)).trans created.2,created.1⟩

theorem sourceGraphCellStore_oldSets {before after : OwnedHeap} {dictionary cell : Nat} {node : Int} {values : List Value}
    (live : StorageLive before) (owned : before.owners dictionary = some graphDictionaryRole)
    (run : SourceGraphCellStoreRun dictionary node cell values before after) :
    StoredRegionFrame before after (fun role => role = graphSuccessorRole) := by
  cases run with
  | store allocate assign =>
    have first : StoredRegionFrame _ _ (fun role => role = graphSuccessorRole) := fun address role old _ => allocateOwned_old_frame live old allocate
    have current := (allocateOwned_old_frame live owned allocate).2.trans owned
    obtain ⟨entries,order,typed⟩ := dictionaryWrite_beforeType assign
    have second := storedRegionFrame_ofRole (dictionaryWrite_roleFrame typed current assign)
      (region := fun role => role = graphSuccessorRole) (by intro role equal; subst role; simp [graphSuccessorRole,graphDictionaryRole])
    exact storedRegionFrame_trans first second

theorem graphPayloadFrame_oldSets {before after : OwnedHeap} (frame : GraphPayloadFrame before after) :
    StoredRegionFrame before after (fun role => role = graphSuccessorRole) := by
  intro address role owned equal
  subst role
  exact frame _ _ owned (by simp [GraphPayloadRegion,graphSuccessorRole])

theorem sourceCallerInsertionRegisterRun_oldSets {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionRegisterRun layout node before after) :
    StoredRegionFrame before after (fun role => role = graphSuccessorRole) := by
  obtain ⟨first,prepared,successor,predecessor,succ,pred,preparedMemory,tail⟩ := sourceCallerInsertionRegisterRun_graphTail memory run
  have firstFrame := sourceGraphCellStore_oldSets memory.storage.core.live memory.storage.successors.owned succ
  have firstMemory := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.freshEmpty succ)
  have secondFrame := sourceGraphCellStore_oldSets firstMemory.storage.core.live firstMemory.storage.predecessors.owned pred
  exact storedRegionFrame_trans firstFrame (storedRegionFrame_trans secondFrame (graphPayloadFrame_oldSets tail))

theorem sourceCallerInsertionCleanupRun_oldSets {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (run : SourceCallerInsertionCleanupRun layout node before after) :
    StoredRegionFrame before after (fun role => role = graphSuccessorRole) := by
  obtain ⟨first,second,succ,pred,secondMemory,tail⟩ := sourceCallerInsertionCleanupRun_graphTail memory run
  obtain ⟨succData,succOrder,succTyped⟩ := memory.storage.successors.typed
  have firstFrame := storedRegionFrame_ofRole (dictionaryDelete_roleFrame succTyped memory.storage.successors.owned succ)
    (region := fun role => role = graphSuccessorRole) (by intro role equal; subst role; simp [graphSuccessorRole,graphDictionaryRole])
  have firstMemory := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.deleteKey succ)
  obtain ⟨predData,predOrder,predTyped⟩ := firstMemory.storage.predecessors.typed
  have secondFrame := storedRegionFrame_ofRole (before := ⟨first,before.owners⟩) (dictionaryDelete_roleFrame predTyped firstMemory.storage.predecessors.owned pred)
    (region := fun role => role = graphSuccessorRole) (by intro role equal; subst role; simp [graphSuccessorRole,graphDictionaryRole])
  exact storedRegionFrame_trans firstFrame (storedRegionFrame_trans secondFrame (graphPayloadFrame_oldSets tail))

theorem sourceCallerInsertionRegisterRun_freshSets {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    ∃ successor predecessor,
      readSubscript after.heap (.reference layout.successors) (.integer node) = some (.reference successor) ∧
      readSubscript after.heap (.reference layout.predecessors) (.integer node) = some (.reference predecessor) ∧
      after.heap successor = some (.set []) ∧ after.heap predecessor = some (.set []) ∧
      after.owners successor = some graphSuccessorRole ∧ after.owners predecessor = some graphSuccessorRole := by
  obtain ⟨first,prepared,successor,predecessor,succ,pred,preparedMemory,tail⟩ := sourceCallerInsertionRegisterRun_graphTail memory run
  have succData := sourceGraphCellStore_setData succ
  have predData := sourceGraphCellStore_setData pred
  have firstMemory := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.freshEmpty succ)
  have predFrame := sourceGraphCellStore_oldSets firstMemory.storage.core.live firstMemory.storage.predecessors.owned pred
  have succCurrent := predFrame successor graphSuccessorRole succData.2.2 rfl
  obtain ⟨entries,order,typed⟩ := firstMemory.storage.successors.typed
  have dictionarySame := sourceGraphCellStore_otherObject typed different pred
  have succRead : readSubscript prepared.heap (.reference layout.successors) (.integer node) = some (.reference successor) := by
    simpa only [readSubscript,dictionarySame] using succData.1
  have succDictionary := (tail _ _ preparedMemory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have predDictionary := (tail _ _ preparedMemory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have succFinal := tail successor graphSuccessorRole (succCurrent.2.trans succData.2.2) (by simp [GraphPayloadRegion,graphSuccessorRole])
  have predFinal := tail predecessor graphSuccessorRole predData.2.2 (by simp [GraphPayloadRegion,graphSuccessorRole])
  exact ⟨successor,predecessor,by simpa only [readSubscript,succDictionary] using succRead,
    by simpa only [readSubscript,predDictionary] using predData.1,
    succFinal.1.trans (succCurrent.1.trans succData.2.1),predFinal.1.trans predData.2.1,
    succFinal.2.trans (succCurrent.2.trans succData.2.2),predFinal.2.trans predData.2.2⟩

end LNF.Reducible.DfsD3
