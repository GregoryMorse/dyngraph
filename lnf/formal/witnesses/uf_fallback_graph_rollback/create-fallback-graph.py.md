from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s='''import LNF.Reducible.SourceUfFallbackSavedDictionaries
import LNF.Reducible.SourceRebuildVisitedEvolution
import LNF.Reducible.SourceUfFallbackRejectCounter

/-! Graph set cells survive actual rebuild; the only set mutation targets the
fresh visited set. No graph contents after execution are premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem prepare_set {before after : OwnedHeap}
    {intervals reverse graph allsources visited address : Nat} {mode : Option Nat}
    {node time nextTime : Int} {pre cursor : Value} {values : List Value}
    (different : address ≠ visited) (typed : before.heap address = some (.set values))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited mode node time pre before cursor nextTime after) :
    after.heap address = before.heap address := by
  cases run with
  | resume => rfl
  | fresh pending clock iterator =>
    have first : _ := typed
    cases clock with
    | enter visit interval reverseWrite =>
      have visitFrame : _ := visitedInsert_other visit different
      have current := visitFrame.trans typed
      cases interval with
      | store allocate assign =>
        have allocated := allocateOwned_existingObjects allocate _ _ current
        have assigned := dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation assign) _ _ (allocated.trans current)
        have reversed := dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation reverseWrite) _ _ (assigned.trans (allocated.trans current))
        have frame := reversed.trans (assigned.trans (allocated.trans visitFrame))
        cases iterator with
        | native mode source allocate => exact (allocateOwned_existingObjects allocate _ _ (frame.trans typed)).trans frame
        | sorted mode source keys enumeration allocate => exact (allocateOwned_existingObjects allocate _ _ (frame.trans typed)).trans frame

private theorem loop_set {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited address : Nat} {mode : Option Nat}
    {time finalTime : Int} {values : List Value}
    (different : address ≠ visited) (typed : before.heap address = some (.set values))
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited mode time before finalTime after) :
    after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | step length notEmpty pop nodeRead preRead prepare scan tail ih =>
    have first := arrayMutation_setObjectFrame (rebuildArrayPop_mutation pop) _ _ typed
    have second := prepare_set different (first.trans typed) prepare
    have third := sourceRebuildScan_visitedFrame scan _ _ (second.trans (first.trans typed))
    exact (ih (third.trans (second.trans (first.trans typed)))).trans (third.trans (second.trans first))

'''
# copy native assign-set helper
src=(f/'SourceUfFallbackRejectCounter.lean').read_text();s+=src[src.index('private theorem assign_set'):src.index('private theorem assign_graph')]
s+='''theorem sourceUfRebuild_graphSetFrame {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph sources allsources stack visited intervals reverse address : Nat} {mode : Option Nat}
    {values : List Value}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (typed : before.heap address = some (.set values))
    (owned : before.owners address = some graphSuccessorRole)
    (run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse mode before after) :
    after.heap address = before.heap address := by
  cases run with
  | rebuild rootRead rootList graphRead setup seed loop returnTuple unpack treeLocal intervalLocal reverseLocal treeWrite intervalWrite reverseWrite =>
    have first := allocateOwned_old_frame live owned rootList
    have argumentsLive := allocateOwned_live live rootList
    have argumentsRegistry := graphRegistry_allocate live registry rootList
    have constructedStorage := sourceRebuildSetupSeed_maintained argumentsLive argumentsRegistry setup seed
    have setupLive := (sourceRebuildSetup_registry argumentsLive argumentsRegistry setup).1
    have setupFrame : PrivateStorageFrame _ _ := by
      cases setup with
      | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
        have live1 := allocateOwned_live argumentsLive filterList
        have live2 := allocateOwned_live live1 concatenate
        have live3 := allocateOwned_live live2 initialTuple
        have live4 := allocateOwned_live live3 initialStack
        exact privateStorageFrame_trans (privateStorageFrame_trans (privateStorageFrame_trans
          (privateStorageFrame_trans (privateStorageFrame_allocation argumentsLive filterList)
            (privateStorageFrame_allocation live1 concatenate)) (privateStorageFrame_allocation live2 initialTuple))
            (privateStorageFrame_allocation live3 initialStack)) (privateStorageFrame_allocation live4 initialVisited)
    have second := setupFrame _ _ (first.2.trans owned)
    have third := (sourceBackendSeed_privateFrame setupLive seed).2 _ _ (second.2.trans (first.2.trans owned))
    have visitedOwned := sourceRebuildSetupSeed_visitedOwned setup seed
    have different : address ≠ visited := by
      intro same
      have addressOwned := third.2.trans (second.2.trans (first.2.trans owned))
      rw [same,visitedOwned] at addressOwned
      cases addressOwned
    have fourth := loop_set different (third.1.trans (second.1.trans (first.1.trans typed))) loop
    have loopStorage := sourceRebuildWhile_maintained constructedStorage loop
    have fifth := allocateOwned_existingObjects returnTuple _ _ (fourth.trans (third.1.trans (second.1.trans (first.1.trans typed))))
    have initial := fifth.trans (fourth.trans (third.1.trans (second.1.trans first.1)))
    have sixth := assign_set (initial.trans typed) treeWrite
    have seventh := assign_set (sixth.trans (initial.trans typed)) intervalWrite
    exact (assign_set (seventh.trans (sixth.trans (initial.trans typed))) reverseWrite).trans (seventh.trans (sixth.trans initial))

end LNF.Reducible.DfsD3
'''
(f/'SourceUfFallbackGraphSets.lean').write_text(s)
