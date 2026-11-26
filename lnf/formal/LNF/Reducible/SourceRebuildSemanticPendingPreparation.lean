module

public import LNF.Reducible.SourceRebuildSemanticPendingPop

public section

/-! Actual preparation protects existing semantic cursors; fresh entry filters
    obligations using the executed visited insertion. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

private theorem allocation_oldOwner {before after : OwnedHeap}
    {address location : Nat} {role oldRole : StorageRole} {object oldObject : Object}
    (typed : before.heap location = some oldObject)
    (owned : before.owners location = some oldRole)
    (run : allocateOwned before address role object = some after) :
    after.owners location = some oldRole := by
  have different : location ≠ address := by
    intro same
    have fresh := allocateOwned_fresh run
    rw [← same,typed] at fresh
    cases fresh
  obtain ⟨heap,owners⟩ := allocateOwned_result run
  simpa [owners,different] using owned

private theorem enterCursorFrame {before after : OwnedHeap}
    {intervals reverse visited stack : Nat} {node time : Int} {values : List Value}
    (owned : before.owners stack = some (.privateStorage 11))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    after.owners stack = some (.privateStorage 11) ∧ after.heap stack = some (.array values) := by
  have finalTyped := sourceRebuildEnterClock_arrayContents typed run
  cases run with
  | @enter visitedHeap afterHeap intervalled cell visit interval reverseWrite =>
    obtain ⟨previous,current,visitedTyped,currentTyped,membership⟩ := rebuildVisitedInsert_membership visit
    have different : stack ≠ visited := by
      intro same
      rw [same,visitedTyped] at typed
      cases typed
    have visitedStack := (visitedInsert_otherSetFrame different visit).trans typed
    cases interval with
    | @store allocated assigned allocate assign =>
      have allocatedOwner := allocation_oldOwner (before := ⟨visitedHeap,before.owners⟩)
        (after := allocated) visitedStack owned allocate
      exact ⟨allocatedOwner,finalTyped⟩

private theorem preCursorFrame {before after : OwnedHeap}
    {graph allsources stack : Nat} {order : Option Nat} {node : Int} {pre : Value} {values : List Value}
    (owned : before.owners stack = some (.privateStorage 11))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildPreRun graph allsources order node before pre after) :
    after.owners stack = some (.privateStorage 11) ∧ after.heap stack = some (.array values) := by
  cases run with
  | native mode source allocate =>
    exact ⟨allocation_oldOwner typed owned allocate,
      (allocateOwned_existingObjects allocate _ _ typed).trans typed⟩
  | sorted mode source keys enumeration allocate =>
    exact ⟨allocation_oldOwner typed owned allocate,
      (allocateOwned_existingObjects allocate _ _ typed).trans typed⟩

private theorem prepareCursorFrame {before after : OwnedHeap}
    {intervals reverse graph allsources visited stack : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre cursor : Value} {values : List Value}
    (owned : before.owners stack = some (.privateStorage 11))
    (typed : before.heap stack = some (.array values))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before cursor nextTime after) :
    after.owners stack = some (.privateStorage 11) ∧ after.heap stack = some (.array values) := by
  cases run with
  | fresh pending clock iterator =>
    obtain ⟨enteredOwner,enteredTyped⟩ := enterCursorFrame owned typed clock
    exact preCursorFrame enteredOwner enteredTyped iterator
  | resume => exact ⟨owned,typed⟩

theorem sourceRebuildPrepare_existingCursorFrame {before after : OwnedHeap}
    {intervals reverse graph allsources visited address : Nat} {node time nextTime : Int}
    {pre prepared : Value} {values : List Value}
    (owned : before.owners address = some (.privateStorage 11))
    (typed : before.heap address = some (.array values))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
      before prepared nextTime after) :
    after.owners address = some (.privateStorage 11) ∧ after.heap address = some (.array values) :=
  prepareCursorFrame owned typed run

theorem sourceRebuildSemanticPendingDebt_prepareFrame {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {rootValues previous : List Value} {before after : OwnedHeap}
    {intervals reverse graph allsources visited : Nat} {node time nextTime : Int}
    {prepared : Value} {row : RebuildPendingRow}
    (valid : SourceRebuildPendingCursor before row.2.2)
    (visitedTyped : before.heap visited = some (.set previous))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time .none
      before prepared nextTime after) :
    ∀ candidate, SourceRebuildSemanticPendingDebt after layout successors rootValues allsources visited row candidate ↔
      candidate ≠ node ∧ SourceRebuildSemanticPendingDebt before layout successors rootValues allsources visited row candidate := by
  obtain ⟨current,currentTyped,membership,clock⟩ := sourceRebuildPrepare_visitedMembership visitedTyped run
  have falseRelation : ∀ candidate, nativeIntSetContains after.heap (.reference visited) candidate = some false ↔
      candidate ≠ node ∧ nativeIntSetContains before.heap (.reference visited) candidate = some false := by
    intro candidate
    have members := membership (.integer candidate)
    simp only [true_and,Value.integer.injEq] at members
    simp only [nativeIntSetContains,visitedTyped,currentTyped,members,Option.some.injEq,
      decide_eq_false_iff_not,not_or]
    exact and_comm
  have cursorFrame : ∀ address, row.2.2 = .reference address →
      after.heap address = before.heap address ∧ before.owners address = some (.privateStorage 11) := by
    intro address equal
    rcases valid with none | ⟨oldAddress,oldReceiver,oldIndex,oldEqual,oldOwned,oldTyped⟩
    · rw [none] at equal
      cases equal
    · have same : oldAddress = address := Value.reference.inj (oldEqual.symm.trans equal)
      subst oldAddress
      have frame := sourceRebuildPrepare_existingCursorFrame oldOwned oldTyped run
      exact ⟨frame.2.trans oldTyped.symm,oldOwned⟩
  have suffix := (sourceRebuildPrepare_freshSuffixDebt visitedTyped run).2.2
  intro candidate
  constructor
  · rintro ⟨semanticNode,label,none | ⟨address,index,equal,owned,typed,debt⟩⟩
    · obtain ⟨preNone,candidateEqual,unvisited⟩ := none
      obtain ⟨different,oldUnvisited⟩ := (falseRelation candidate).mp unvisited
      exact ⟨different,semanticNode,label,Or.inl ⟨preNone,candidateEqual,oldUnvisited⟩⟩
    · obtain ⟨heapFrame,oldOwned⟩ := cursorFrame address equal
      obtain ⟨different,oldDebt⟩ := (suffix _ index candidate).mp debt
      exact ⟨different,semanticNode,label,Or.inr ⟨address,index,equal,oldOwned,
        by simpa only [heapFrame] using typed,oldDebt⟩⟩
  · rintro ⟨different,semanticNode,label,none | ⟨address,index,equal,owned,typed,debt⟩⟩
    · obtain ⟨preNone,candidateEqual,unvisited⟩ := none
      exact ⟨semanticNode,label,Or.inl ⟨preNone,candidateEqual,(falseRelation candidate).mpr ⟨different,unvisited⟩⟩⟩
    · have frame := sourceRebuildPrepare_existingCursorFrame owned typed run
      exact ⟨semanticNode,label,Or.inr ⟨address,index,equal,frame.1,frame.2,
        (suffix _ index candidate).mpr ⟨different,debt⟩⟩⟩

end LNF.Reducible.DfsD3
