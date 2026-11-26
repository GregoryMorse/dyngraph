module

import LNF.Reducible.SourceRebuildExhaustionCoverage
public import LNF.Reducible.SourceDeletionTreeSetFrames

public section

/-! Visited values evolve through the actual entry, preparation and while
    rules. Tree descent and scan only frame sets; entry inserts its node. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem rebuildVisitedInsert_membership {heap after : Heap} {visited : Nat} {value : Value}
    (run : visitedInsert heap (.reference visited) value = some after) :
    ∃ previous current : List Value, heap visited = some (.set previous) ∧
      after visited = some (.set current) ∧ ∀ candidate,
        candidate ∈ current ↔ candidate = value ∨ candidate ∈ previous := by
  cases typed : heap visited <;> simp [visitedInsert,typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i values
  by_cases present : value ∈ values
  · have same : after = heap := by simpa [present] using run.symm
    subst after
    refine ⟨values,values,by simp [typed],by simp [typed],?_⟩
    intro candidate
    constructor
    · exact Or.inr
    · rintro (rfl | member)
      · exact present
      · exact member
  · have same : after = replaceObject heap visited (.set (value :: values)) := by
      simpa [present] using run.symm
    subst after
    exact ⟨values,value :: values,by simp [typed],by simp [replaceObject],by simp⟩

private theorem arrayStore_setFrame {before after : OwnedHeap} {dictionary : Value}
    {key : Int} {address : Nat} {role : StorageRole} {values : List Value}
    (run : OwnedArrayStoreRun before dictionary key address role values after) : SetObjectFrame before.heap after.heap := by
  cases run with
  | store allocate assign =>
    exact setObjectFrame_trans (allocateOwned_setObjectFrame allocate)
      (dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation assign))

theorem sourceRebuildEnterClock_visitedMembership {before after : OwnedHeap}
    {intervals reverse visited : Nat} {node time : Int}
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    ∃ previous current : List Value, before.heap visited = some (.set previous) ∧
      after.heap visited = some (.set current) ∧ ∀ candidate,
        candidate ∈ current ↔ candidate = .integer node ∨ candidate ∈ previous := by
  cases run with
  | enter visit interval reverseWrite =>
    obtain ⟨previous,current,previousTyped,currentTyped,membership⟩ := rebuildVisitedInsert_membership visit
    have first := arrayStore_setFrame interval visited current currentTyped
    have last := dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation reverseWrite)
      visited current (first.trans currentTyped)
    exact ⟨previous,current,previousTyped,last.trans (first.trans currentTyped),membership⟩

private theorem pre_setFrame {before after : OwnedHeap} {graph allsources : Nat}
    {order : Option Nat} {node : Int} {pre : Value}
    (run : SourceRebuildPreRun graph allsources order node before pre after) : SetObjectFrame before.heap after.heap := by
  cases run with
  | native mode source allocate => exact allocateOwned_setObjectFrame allocate
  | sorted mode source keys enumeration allocate => exact allocateOwned_setObjectFrame allocate

theorem sourceRebuildPrepare_visitedMembership {before after : OwnedHeap}
    {intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value} {previous : List Value}
    (typed : before.heap visited = some (.set previous))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) :
    ∃ current : List Value, after.heap visited = some (.set current) ∧
      (∀ candidate, candidate ∈ current ↔ candidate ∈ previous ∨ (pre = .none ∧ candidate = .integer node)) ∧
      nextTime = time + (if pre = .none then 1 else 0) := by
  cases run with
  | fresh pending clock iterator =>
    obtain ⟨old,current,oldTyped,currentTyped,membership⟩ := sourceRebuildEnterClock_visitedMembership clock
    have same : old = previous := Object.set.inj (Option.some.inj (oldTyped.symm.trans typed))
    subst old
    refine ⟨current,(pre_setFrame iterator visited current currentTyped).trans currentTyped,?_,by simp [pending]⟩
    intro candidate
    simpa only [pending,true_and] using (membership candidate).trans or_comm
  | resume initialized =>
    exact ⟨previous,typed,by simp [initialized],by simp [initialized]⟩

private theorem tuplePush_setFrame {before after : OwnedHeap} {stack : Nat} {node : Int} {pre : Value}
    (run : SourceRebuildTuplePushRun stack node pre before after) : SetObjectFrame before.heap after.heap := by
  cases run with
  | push allocate append =>
    exact setObjectFrame_trans (allocateOwned_setObjectFrame allocate)
      (arrayMutation_setObjectFrame (arrayAppend_mutation _ _ _ _ append))

private theorem treeNode_setFrame {before after : OwnedHeap} {tree children cell : Nat} {node : Int}
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) : SetObjectFrame before.heap after.heap := by
  cases run with
  | add allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    exact setObjectFrame_trans (allocateOwned_setObjectFrame allocate)
      (setObjectFrame_trans (dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation childAssign))
        (setObjectFrame_trans (dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation parentAssign))
          (arrayMutation_setObjectFrame (arrayAppend_mutation _ _ _ _ append))))

theorem sourceRebuildDescend_visitedFrame {before after : OwnedHeap} {tree children stack : Nat}
    {parent child : Int} {pre : Value}
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    SetObjectFrame before.heap after.heap := by
  cases run with
  | descend treeNode treeEdge parentPush childPush =>
    exact setObjectFrame_trans (treeNode_setFrame treeNode)
      (setObjectFrame_trans (sourceTreeAddEdge_setFrame treeEdge)
        (setObjectFrame_trans (tuplePush_setFrame parentPush) (tuplePush_setFrame childPush)))

private theorem next_setFrame {heap after : Heap} {cursor : Value} {order : Option Nat}
    {index : Nat} {result : Option Int}
    (run : SourceRebuildNextRun order cursor index heap result after) : SetObjectFrame heap after := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    exact arrayMutation_setObjectFrame (arraySet_mutation advance)
  | nativeDone => exact fun _ _ _ => rfl
  | sortedYield => exact fun _ _ _ => rfl
  | sortedDone => exact fun _ _ _ => rfl

theorem sourceRebuildScan_visitedFrame {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited : Nat} {order : Option Nat}
    {node time finalTime : Int} {pre : Value} {index : Nat}
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited order node time pre index before finalTime after) :
    SetObjectFrame before.heap after.heap := by
  induction run with
  | skip next guard tail ih => exact setObjectFrame_trans (next_setFrame next) ih
  | child next guard descend => exact setObjectFrame_trans (next_setFrame next) (sourceRebuildDescend_visitedFrame descend)
  | exhausted next clock =>
    cases clock with
    | exit lookup slot reverseWrite =>
      exact setObjectFrame_trans (next_setFrame next)
        (setObjectFrame_trans (arrayMutation_setObjectFrame (arraySet_mutation slot))
          (dictionaryMutation_setFrame (dictionaryWrite_dictionaryMutation reverseWrite)))

theorem sourceRebuildWhile_visitedMonotone {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited : Nat} {order : Option Nat}
    {time finalTime : Int} {previous : List Value}
    (typed : before.heap visited = some (.set previous))
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order time before finalTime after) :
    ∃ current : List Value, after.heap visited = some (.set current) ∧
      ∀ candidate ∈ previous, candidate ∈ current := by
  induction run generalizing previous with
  | done => exact ⟨previous,typed,fun _ member => member⟩
  | step length notEmpty pop nodeRead preRead prepare scan tail ih =>
    have popFrame := arrayMutation_setObjectFrame (rebuildArrayPop_mutation pop) visited previous typed
    obtain ⟨middle,middleTyped,membership,nextTime⟩ := sourceRebuildPrepare_visitedMembership (popFrame.trans typed) prepare
    have scanFrame := sourceRebuildScan_visitedFrame scan visited middle middleTyped
    obtain ⟨current,currentTyped,subset⟩ := ih (scanFrame.trans middleTyped)
    exact ⟨current,currentTyped,fun candidate member => subset candidate ((membership candidate).mpr (Or.inl member))⟩

end LNF.Reducible.DfsD3
