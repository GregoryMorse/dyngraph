module

public import LNF.Reducible.SourceRebuildIntervalValidScan
public import LNF.Reducible.SourceWholeRebuildPendingStack
import LNF.Reducible.SourceRebuildTimeBounds

public section

/-! Actual native pending stack discharges cursor ownership for clock bounds. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem pop_shape {before : OwnedHeap} {after : Heap} {value : Value}
    {tree children intervals reverse graph stack : Nat} {ceiling : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (stackOwned : before.owners stack = some privateStackRole)
    (shape : SourceIntervalPayloadValidBelowShape before.heap intervals ceiling)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) : SourceIntervalPayloadValidBelowShape after intervals ceiling := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have typed := clock.intervalHeap
  rw [← same] at typed
  have dictionaryFrame := arrayMutation_dictionary _ _ (rebuildArrayPop_mutation run) _ _ _ typed
  intro candidate cell read
  have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some cell :=
    by simpa only [readSubscript,dictionaryFrame] using read
  obtain ⟨address,start,post,reference,array,startBound,postBound⟩ := shape candidate cell previous
  obtain ⟨ownedAddress,ownedReference,owned⟩ := clock.cellsOwned candidate cell previous
  have equal : ownedAddress = address := Value.reference.inj (ownedReference.symm.trans reference)
  subst ownedAddress
  have different := storage_roles_separate before.owners address stack (.intervalList candidate)
    privateStackRole owned stackOwned (by simp [privateStackRole])
  have frame := callerArrayPop_addressFrame different run
  exact ⟨address,start,post,reference,frame.trans array,startBound,postBound⟩

theorem sourceRebuildWhile_intervalValid {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited : Nat}
    {time finalTime : Int} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (shape : SourceIntervalPayloadValidBelowShape before.heap intervals time)
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
      time before finalTime after) : SourceIntervalPayloadValidBelowShape after.heap intervals finalTime := by
  induction run generalizing rows with
  | done guard => exact shape
  | @step before prepared iterated after popped tuple pre nextPre size node time preparedTime nextTime finalTime
      length notEmpty pop nodeRead preRead prepare scan tail ih =>
    obtain ⟨priorRows,tuple,decomposition,valueEqual,poppedPending,poppedCursor⟩ :=
      sourceRebuildPendingStack_pop pending pop nodeRead preRead
    have poppedHistory : MaintainedBackendHistory tree children intervals reverse graph _ _ :=
      .array (rebuildArrayPop_mutation pop) (.done _)
    have poppedStorage := maintainedHistory_projection storage poppedHistory
    have poppedShape := pop_shape storage pending.owned shape pop
    have preparedShape := sourceRebuildPrepare_intervalValidBelow poppedStorage poppedShape prepare
    have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
    have preparedPending := sourceRebuildPendingStack_prepare poppedPending prepare
    obtain ⟨address,receiver,index,equal,cursorOwned,cursorTyped⟩ := sourceRebuildPendingCursor_prepare poppedCursor prepare
    rw [equal] at scan
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have first := maintainedHistory_attributeFrame attributeTyped poppedHistory
    dsimp only at first
    have second := maintainedHistory_attributeFrame (first.trans attributeTyped) prepareHistory
    dsimp only at second
    have preparedField : readAttribute prepared.heap (.reference tree) "succ" = some (.reference children) :=
      by simpa only [readAttribute,second,first] using childField
    have scannedShape := sourceRebuildScan_intervalValidBelow preparedStorage preparedPending.owned
      preparedField (by intro mode location same; cases Value.reference.inj same; exact cursorOwned) preparedShape scan
    obtain ⟨iteratedRows,iteratedPending⟩ := sourceRebuildPendingStack_scan preparedStorage preparedPending
      cursorOwned cursorTyped preparedField scan
    have scanHistory := sourceRebuildScan_history preparedStorage scan
    have iteratedStorage := maintainedHistory_projection preparedStorage scanHistory
    have third := maintainedHistory_attributeFrame (second.trans (first.trans attributeTyped)) scanHistory
    exact ih iteratedStorage iteratedPending
      (by simpa only [readAttribute,third,second,first] using childField) scannedShape

theorem sourceBackendSeed_intervalValidBelow {before after : OwnedHeap}
    {ceiling : Int} {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SourceIntervalPayloadValidBelowShape after.heap intervals ceiling := by
  cases run with
  | seed tree clock =>
    cases clock with
    | dictionaries interval rev =>
      have empty := (allocateOwned_new_role interval).2
      have frame := allocateOwned_existingObjects rev _ _ empty
      intro node value read
      simp [readSubscript,frame,empty] at read


theorem sourceWholeRebuild_intervalValid {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    ∃ controls constructed looped finalTime returnedTuple,
      SourceRebuildSetupRun sources graph allsources stack visited before controls ∧
      SourceBackendSeedRun layout 0 false false intervals reverse controls constructed ∧
      SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited none
        1 constructed finalTime looped ∧
      allocateOwned looped returnedTuple (.privateStorage 14)
        (.array [.reference layout.tree,.reference intervals,.reference reverse]) = some after ∧
      1 ≤ finalTime ∧ SourceIntervalPayloadValidBelowShape after.heap intervals finalTime := by
  cases run with
  | @rebuild controls constructed looped after finalTime returnedTuple setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    obtain ⟨tuple,pending⟩ := sourceRebuildSetupSeed_pendingStack live setup seed
    obtain ⟨attributeOrder,attributes⟩ := sourceBackendSeed_attributes seed
    have field : readAttribute constructed.heap (.reference layout.tree) "succ" = some (.reference layout.successors) := by
      simp [readAttribute,attributes,constructorAttributes,attributePut]
    have bounds := sourceRebuildWhile_intervalValid storage pending field
      (sourceBackendSeed_intervalValidBelow seed) loop
    have monotone := sourceRebuildWhile_timeMonotone loop
    have current := sourceRebuildWhile_maintained storage loop
    obtain ⟨clock⟩ := current.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have typed := clock.intervalHeap
    rw [← same] at typed
    have dictionaryFrame := allocateOwned_existingObjects returnTuple _ _ typed
    refine ⟨controls,constructed,looped,finalTime,returnedTuple,setup,seed,loop,returnTuple,monotone,?_⟩
    intro node value read
    have previous : readSubscript looped.heap (.reference intervals) (.integer node) = some value :=
      by simpa only [readSubscript,dictionaryFrame] using read
    obtain ⟨address,start,post,reference,array,startBound,postBound⟩ := bounds node value previous
    exact ⟨address,start,post,reference,(allocateOwned_existingObjects returnTuple _ _ array).trans array,startBound,postBound⟩

end LNF.Reducible.DfsD3
