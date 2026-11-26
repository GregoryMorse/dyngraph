import LNF.Reducible.SourceUfFallbackGraphSets
import LNF.Reducible.SourceUfRejectPairedRollback
import LNF.Reducible.SourceUfForeignFallbackInputs

/-! Both actual graph dictionaries and every referenced set survive insertion
DFS, the fallback counter write, fresh rebuild and interrupted sweep. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem assign_set {before after : OwnedHeap} {self address : Nat} {name : String}
    {value : Value} {values : List Value}
    (typed : before.heap address = some (.set values))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    after.heap address = before.heap address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases targetTyped : before.heap self <;> simp [treeAttributeAssign,targetTyped] at actual
  rename_i object
  cases object <;> simp at actual
  have separate : address ≠ self := by
    intro same; rw [same,targetTyped] at typed; cases typed
  exact treeAttributeAssign_other targetTyped (ownedTreeAttributeAssign_heapRun run) separate

private theorem assign_graph {before after : OwnedHeap} {self graph : Nat}
    {name : String} {value : Value}
    (registry : GraphCellRegistry before graph)
    (run : ownedTreeAttributeAssign before self name value = some after) :
    GraphCellRegistry after graph := by
  have owners := ownedTreeAttributeAssign_owners run
  obtain ⟨entries,order,typed⟩ := registry.typed
  have frame := ufAttributeAssign_dictionaryFrame typed run
  refine ⟨by simpa only [owners] using registry.owned,⟨entries,order,frame.trans typed⟩,?_⟩
  intro key value read
  have beforeRead : readSubscript before.heap (.reference graph) (.integer key) = some value := by
    simpa only [readSubscript,frame] using read
  obtain ⟨cell,values,reference,owned,setRead⟩ := registry.cells key value beforeRead
  exact ⟨cell,values,reference,by simpa only [owners] using owned,(assign_set setRead run).trans setRead⟩


private theorem foreignFailure_graphSetFrame {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token address : Nat}
    {mode : Option Nat} {values : List Value}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (callerOwned : before.owners self = some (.privateStorage token))
    (typed : before.heap address = some (.set values))
    (owned : before.owners address = some graphSuccessorRole)
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest mode before after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  cases run with
  | failure dfs evaluated sweep =>
    have first := sourceUfRebuild_graphSetFrame live registry typed owned dfs
    have storage := sourceUfRebuild_dfsStorage live registry callerOwned dfs
    have memory := (sourceUfSweep_traversalMemory storage.1.core.live sweep).1
    have owners := sourceUfRebuild_dfsOldOwners live registry dfs _ _ owned
    exact ⟨(memory.objects _ _ (first.trans typed)).trans first,
      (memory.owners _ _ owners).trans owned.symm⟩

private theorem segment_set {before entered after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token address : Nat}
    {mode : Option Nat} {count : Int} {values : List Value}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (callerOwned : before.owners self = some (.privateStorage token))
    (typed : before.heap address = some (.set values)) (owned : before.owners address = some graphSuccessorRole)
    (increment : ownedTreeAttributeAssign before self "fallback_ops" (.integer (count + 1)) = some entered)
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest mode entered after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  have first := assign_set typed increment
  have owners := ownedTreeAttributeAssign_owners increment
  have second := foreignFailure_graphSetFrame (ownedTreeAttributeAssign_live live increment)
    (assign_graph registry increment) (by simpa only [owners] using callerOwned)
    (first.trans typed) (by simpa only [owners] using owned) run
  exact ⟨second.1.trans first,by simpa only [owners] using second.2⟩

private theorem segment_dictionary {before entered after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token address : Nat}
    {mode : Option Nat} {count : Int} {entries : Int → Option Value} {order : List Int}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (callerOwned : before.owners self = some (.privateStorage token))
    (typed : before.heap address = some (.dictionary entries order)) (owned : before.owners address = some graphDictionaryRole)
    (increment : ownedTreeAttributeAssign before self "fallback_ops" (.integer (count + 1)) = some entered)
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest mode entered after) :
    after.heap address = before.heap address ∧ after.owners address = before.owners address := by
  have first := ufAttributeAssign_dictionaryFrame typed increment
  have owners := ownedTreeAttributeAssign_owners increment
  have second := sourceUfFallbackFailure_savedDictionaryFrame (ownedTreeAttributeAssign_live live increment)
    (assign_graph registry increment) (by simpa only [owners] using callerOwned)
    (first.trans typed) (by simpa only [owners,graphDictionaryRole] using owned) run
  exact ⟨second.1.trans first,second.2.trans owned.symm⟩

private theorem segment_registry {before entered after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token dictionary : Nat}
    {mode : Option Nat} {count : Int}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (callerOwned : before.owners self = some (.privateStorage token))
    (old : GraphCellRegistry before dictionary)
    (increment : ownedTreeAttributeAssign before self "fallback_ops" (.integer (count + 1)) = some entered)
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest mode entered after) :
    GraphCellRegistry after dictionary ∧ after.heap dictionary = before.heap dictionary := by
  obtain ⟨entries,order,typed⟩ := old.typed
  have dict := segment_dictionary live registry callerOwned typed old.owned increment run
  refine ⟨⟨dict.2.trans old.owned,⟨entries,order,dict.1.trans typed⟩,?_⟩,dict.1⟩
  intro key value read
  have original : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa only [readSubscript,dict.1] using read
  obtain ⟨cell,values,reference,owned,cellTyped⟩ := old.cells key value original
  have row := segment_set live registry callerOwned cellTyped owned increment run
  exact ⟨cell,values,reference,row.2.trans owned,row.1.trans cellTyped⟩

theorem sourceUfForeignFallbackReject_graphRows
    {inserted probed dryAfter entered after : OwnedHeap} {tree children intervals reverse succ pred : Nat} {x y : Int}
    {layout : TreeConstructorLayout}
    {self sources allsources stack visited freshIntervals freshReverse parents types lp forest token : Nat}
    {mode : Option Nat} {count : Int}
    (storage : CallerGraphStorage inserted tree children intervals reverse succ pred)
    (dfs : SourceCallerInsertionDfsRun tree children intervals reverse succ x y inserted probed)
    (callerOwned : inserted.owners self = some (.privateStorage token))
    {body : Nat}
    (dry : SourceUfDryCallRun ⟨self,tree,intervals⟩ x y probed dryAfter .foreign body)
    (increment : ownedTreeAttributeAssign dryAfter self "fallback_ops" (.integer (count + 1)) = some entered)
    (fallback : SourceUfFallbackFailureRun layout self succ pred sources allsources stack visited freshIntervals freshReverse parents types lp forest mode entered after) :
    GraphCellRegistry after succ ∧ GraphCellRegistry after pred ∧
    after.heap succ = inserted.heap succ ∧ after.heap pred = inserted.heap pred ∧
    ∀ dictionary, (dictionary = succ ∨ dictionary = pred) → ∀ key cell,
      readSubscript inserted.heap (.reference dictionary) (.integer key) = some (.reference cell) →
      readSubscript after.heap (.reference dictionary) (.integer key) = some (.reference cell) ∧
      after.heap cell = inserted.heap cell ∧ after.owners cell = inserted.owners cell := by
  have dfsResult := sourceCallerInsertionDfsRun_result storage dfs
  have graphFrame := dfsResult.2.2.1
  have probedOwned := sourceCallerInsertionDfsRun_oldOwners storage dfs _ _ callerOwned
  have dryStorage := sourceUfDryCall_storage dfsResult.1.core.live dfsResult.1.core.fields dry
  have drySucc := sourceUfDryCall_graphRegistry dfsResult.1.successors dry
  have dryPred := sourceUfDryCall_graphRegistry dfsResult.1.predecessors dry
  have dryOwned := dryStorage.2.2 _ _ probedOwned
  have succDry := segment_registry dryStorage.1 drySucc.1 dryOwned drySucc.1 increment fallback
  have predDry := segment_registry dryStorage.1 drySucc.1 dryOwned dryPred.1 increment fallback
  have succDfs := graphFrame _ _ storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])
  have predDfs := graphFrame _ _ storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])
  have succFrame := succDry.2.trans (drySucc.2.trans succDfs.1)
  have predFrame := predDry.2.trans (dryPred.2.trans predDfs.1)
  refine ⟨succDry.1,predDry.1,succFrame,predFrame,?_⟩
  intro dictionary selected key cell read
  have registry : GraphCellRegistry inserted dictionary := by
    rcases selected with rfl | rfl
    · exact storage.successors
    · exact storage.predecessors
  have dictFrame : after.heap dictionary = inserted.heap dictionary := by
    rcases selected with rfl | rfl
    · exact succFrame
    · exact predFrame
  obtain ⟨actual,values,reference,owned,typed⟩ := registry.cells key (.reference cell) read
  have same : cell = actual := by injection reference
  subst actual
  have first := graphFrame _ _ owned (by simp [GraphPayloadRegion,graphSuccessorRole])
  have middle := sourceUfDryCall_setFrame (first.1.trans typed) dry
  have second := segment_set dryStorage.1 drySucc.1 dryOwned (middle.1.trans (first.1.trans typed)) (middle.2.trans (first.2.trans owned)) increment fallback
  exact ⟨by simpa only [readSubscript,dictFrame] using read,
    second.1.trans (middle.1.trans first.1),second.2.trans (middle.2.trans first.2)⟩


end LNF.Reducible.DfsD3
