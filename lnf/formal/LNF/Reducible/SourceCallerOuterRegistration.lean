module

public import LNF.Reducible.SourceCallerEmptyGraphSetRollback

public section

/-! Actual CURRENT [a,b] registration choices from ordinary original graph
    data, including repeated endpoints; cleanup empty/absent guards are exact. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceGraphCellStore_otherKey {before after : OwnedHeap} {dictionary cell : Nat} {node key : Int} {values : List Value}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap dictionary = some (.dictionary entries order)) (different : key ≠ node)
    (run : SourceGraphCellStoreRun dictionary node cell values before after) :
    readSubscript after.heap (.reference dictionary) (.integer key) = readSubscript before.heap (.reference dictionary) (.integer key) := by
  cases run with
  | @store allocated afterHeap allocate assign =>
    have frame := allocateOwned_existingObjects allocate _ _ typed
    have result := dictionaryWrite_dictionary allocated.heap afterHeap dictionary entries order node (.reference cell) (frame.trans typed) assign
    simp [readSubscript,result,typed,different]

theorem sourceCallerInsertionRegisterRun_otherKeys {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node key : Int}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors) (different : key ≠ node)
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    readSubscript after.heap (.reference layout.successors) (.integer key) = readSubscript before.heap (.reference layout.successors) (.integer key) ∧
    readSubscript after.heap (.reference layout.predecessors) (.integer key) = readSubscript before.heap (.reference layout.predecessors) (.integer key) := by
  obtain ⟨first,prepared,successor,predecessor,succ,pred,preparedMemory,tail⟩ := sourceCallerInsertionRegisterRun_graphTail memory run
  obtain ⟨succEntries,succOrder,succTyped⟩ := memory.storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := memory.storage.predecessors.typed
  have succQuery := sourceGraphCellStore_otherKey succTyped different succ
  have predFirst := sourceGraphCellStore_otherObject predTyped (Ne.symm differentDictionaries) succ
  have firstMemory := sourceJointCallerMemory_graphMutation memory (Or.inl rfl) (.freshEmpty succ)
  obtain ⟨firstEntries,firstOrder,firstTyped⟩ := firstMemory.storage.successors.typed
  have succSecond := sourceGraphCellStore_otherObject firstTyped differentDictionaries pred
  have predQuery := sourceGraphCellStore_otherKey (predFirst.trans predTyped) different pred
  have succTail := (tail _ _ preparedMemory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have predTail := (tail _ _ preparedMemory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  exact ⟨by simpa only [readSubscript,succTail,succSecond] using succQuery,
    by simpa only [readSubscript,predTail,predFirst] using predQuery⟩

theorem sourceCallerInsertionRegisterLoop_twoFresh {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {source target : Int}
    {successors predecessors : Int → Option Value} {successorOrder predecessorOrder : List Int}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors)
    (different : source ≠ target)
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (sourceAbsent : successors source = none) (targetAbsent : successors target = none) (sourcePredAbsent : predecessors source = none)
    (run : SourceCallerInsertionRegisterLoop layout [source,target] before after) :
    ∃ middle, SourceCallerInsertionRegisterRun layout source before middle ∧ SourceCallerInsertionRegisterRun layout target middle after := by
  have firstFalse : sourceGraphKeyContains before.heap layout.successors source = some false := by simp [sourceGraphKeyContains,succTyped,sourceAbsent]
  cases run with
  | present guard tail => rw [firstFalse] at guard; cases guard
  | @fresh _ _ _ middle _ guard head tail =>
    obtain ⟨s,p,currentSucc,currentPred⟩ := sourceCallerInsertionRegisterRun_graphObjects memory differentDictionaries succTyped predTyped sourceAbsent sourcePredAbsent head
    have secondFalse : sourceGraphKeyContains middle.heap layout.successors target = some false := by simp [sourceGraphKeyContains,currentSucc,Ne.symm different,targetAbsent]
    cases tail with
    | present guard tail => rw [secondFalse] at guard; cases guard
    | fresh guard second tail => cases tail; exact ⟨_,head,second⟩

theorem sourceCallerInsertionRegisterLoop_repeatedFresh {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {node : Int}
    {successors predecessors : Int → Option Value} {successorOrder predecessorOrder : List Int}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors)
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (sourceAbsent : successors node = none) (predAbsent : predecessors node = none)
    (run : SourceCallerInsertionRegisterLoop layout [node,node] before after) : SourceCallerInsertionRegisterRun layout node before after := by
  have firstFalse : sourceGraphKeyContains before.heap layout.successors node = some false := by simp [sourceGraphKeyContains,succTyped,sourceAbsent]
  cases run with
  | present guard tail => rw [firstFalse] at guard; cases guard
  | @fresh _ _ _ middle _ guard head tail =>
    obtain ⟨s,p,currentSucc,currentPred⟩ := sourceCallerInsertionRegisterRun_graphObjects memory differentDictionaries succTyped predTyped sourceAbsent predAbsent head
    have secondTrue : sourceGraphKeyContains middle.heap layout.successors node = some true := by simp [sourceGraphKeyContains,currentSucc]
    cases tail with
    | present guard tail => cases tail; exact head
    | fresh guard second tail => rw [secondTrue] at guard; cases guard

theorem sourceCallerInsertionRegisterLoop_existingThenFresh {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {source target : Int}
    (present : sourceGraphKeyContains before.heap layout.successors source = some true)
    (absent : sourceGraphKeyContains before.heap layout.successors target = some false)
    (run : SourceCallerInsertionRegisterLoop layout [source,target] before after) : SourceCallerInsertionRegisterRun layout target before after := by
  cases run with
  | fresh guard head tail => rw [present] at guard; cases guard
  | present guard tail =>
    cases tail with
    | present guard tail => rw [absent] at guard; cases guard
    | fresh guard head tail => cases tail; exact head

theorem sourceCallerInsertionRegisterLoop_freshThenExisting {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {source target : Int}
    {successors predecessors : Int → Option Value} {successorOrder predecessorOrder : List Int} {targetValue : Value}
    (memory : SourceJointCallerMemory before layout) (differentDictionaries : layout.successors ≠ layout.predecessors)
    (succTyped : before.heap layout.successors = some (.dictionary successors successorOrder))
    (predTyped : before.heap layout.predecessors = some (.dictionary predecessors predecessorOrder))
    (sourceAbsent : successors source = none) (sourcePredAbsent : predecessors source = none) (targetPresent : successors target = some targetValue)
    (run : SourceCallerInsertionRegisterLoop layout [source,target] before after) : SourceCallerInsertionRegisterRun layout source before after := by
  have different : source ≠ target := by intro same; rw [same,targetPresent] at sourceAbsent; cases sourceAbsent
  have firstFalse : sourceGraphKeyContains before.heap layout.successors source = some false := by simp [sourceGraphKeyContains,succTyped,sourceAbsent]
  cases run with
  | present guard tail => rw [firstFalse] at guard; cases guard
  | @fresh _ _ _ middle _ guard head tail =>
    obtain ⟨s,p,currentSucc,currentPred⟩ := sourceCallerInsertionRegisterRun_graphObjects memory differentDictionaries succTyped predTyped sourceAbsent sourcePredAbsent head
    have secondTrue : sourceGraphKeyContains middle.heap layout.successors target = some true := by simp [sourceGraphKeyContains,currentSucc,Ne.symm different,targetPresent]
    cases tail with
    | present guard tail => cases tail; exact head
    | fresh guard second tail => rw [secondTrue] at guard; cases guard

theorem sourceCallerInsertionCleanupGuard_empty {heap : Heap} {succ pred successor predecessor : Nat} {node : Int}
    (notRoot : node ≠ 1) (present : sourceGraphKeyContains heap succ node = some true)
    (succRead : readSubscript heap (.reference succ) (.integer node) = some (.reference successor))
    (predRead : readSubscript heap (.reference pred) (.integer node) = some (.reference predecessor))
    (succEmpty : heap successor = some (.set [])) (predEmpty : heap predecessor = some (.set [])) :
    sourceCallerInsertionCleanupGuard heap succ pred node = some true := by
  simp [sourceCallerInsertionCleanupGuard,notRoot,present,predRead,succRead,deletionSetLength,predEmpty,succEmpty]

theorem sourceCallerInsertionCleanupGuard_absent {heap : Heap} {succ pred : Nat} {node : Int}
    (absent : sourceGraphKeyContains heap succ node = some false) : sourceCallerInsertionCleanupGuard heap succ pred node = some false := by
  by_cases root : node = 1
  · subst node; exact sourceCallerInsertionCleanupGuard_root
  · simp [sourceCallerInsertionCleanupGuard,root,absent]

end LNF.Reducible.DfsD3
