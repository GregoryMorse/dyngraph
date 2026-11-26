module

public import LNF.Reducible.SourceRebuildSemanticPendingRows

public section

/-! Actual descent appends semantic rows; exit protects actual saved cursor payloads. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

private theorem exitPrivateArrayFrame {before after : OwnedHeap}
    {tree children intervals reverse graph tuple token : Nat} {node time : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners tuple = some (.privateStorage token))
    (typed : before.heap tuple = some (.array values))
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    after.owners tuple = some (.privateStorage token) ∧ after.heap tuple = some (.array values) := by
  cases run with
  | exit lookup slot reverseWrite =>
    obtain ⟨clock⟩ := storage.core.clock
    obtain ⟨address,reference,cellOwned⟩ := clock.cellsOwned node _ lookup
    rw [reference] at slot
    have actual := slot
    cases cellTyped : before.heap address <;> simp [arraySet,cellTyped] at slot
    rename_i object
    cases object <;> try simp at slot
    have first := arraySet_roleFrame cellTyped cellOwned actual
    have tupleTyped := (first tuple (.privateStorage token) owned (by simp)).trans typed
    exact ⟨owned,(dictionaryWrite_array_frame tupleTyped reverseWrite).trans tupleTyped⟩

theorem sourceRebuildSemanticPendingRows_descendFrame {V : Type u}
    {layout : GraphSourceLayout (Option V)} {before after : OwnedHeap}
    {tree children intervals reverse stack allsources : Nat} {parent child : Int} {pre : Value}
    {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (stackOwned : before.owners stack = some privateStackRole)
    (semantic : SourceRebuildSemanticPendingRows before layout allsources rows)
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    SourceRebuildSemanticPendingRows after layout allsources rows := by
  intro row member
  obtain ⟨node,label,none | ⟨address,index,equal,owned,typed⟩⟩ := semantic row member
  · exact ⟨node,label,Or.inl none⟩
  · obtain ⟨afterOwned,afterTyped⟩ := sourceRebuildDescend_privateCursor storage stackOwned owned typed field run
    exact ⟨node,label,Or.inr ⟨address,index,equal,afterOwned,afterTyped⟩⟩

theorem sourceRebuildSemanticPendingRows_descend {V : Type u}
    {layout : GraphSourceLayout (Option V)} {before after : OwnedHeap}
    {tree children intervals reverse stack allsources cursor : Nat} {parent child : Option V}
    {index : Int} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (pending : SourceRebuildPendingStack before stack rows)
    (semantic : SourceRebuildSemanticPendingRows before layout allsources rows)
    (owned : before.owners cursor = some (.privateStorage 11))
    (typed : before.heap cursor = some (.array [sourceRebuildSemanticReceiver layout allsources parent,.integer index]))
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildDescendRun tree children stack (layout.label parent) (layout.label child)
      (.reference cursor) before after) :
    ∃ parentTuple childTuple, SourceRebuildPendingStack after stack
      (rows ++ [(parentTuple,layout.label parent,.reference cursor),(childTuple,layout.label child,.none)]) ∧
      SourceRebuildSemanticPendingRows after layout allsources
      (rows ++ [(parentTuple,layout.label parent,.reference cursor),(childTuple,layout.label child,.none)]) := by
  obtain ⟨parentTuple,childTuple,afterPending⟩ := sourceRebuildPendingStack_descend storage pending
    (Or.inr ⟨cursor,sourceRebuildSemanticReceiver layout allsources parent,index,rfl,owned,typed⟩) field run
  have saved := sourceRebuildSemanticPendingRows_descendFrame storage pending.owned semantic field run
  obtain ⟨afterOwned,afterTyped⟩ := sourceRebuildDescend_privateCursor storage pending.owned owned typed field run
  refine ⟨parentTuple,childTuple,afterPending,?_⟩
  intro row member
  rw [List.mem_append] at member
  rcases member with old | new
  · exact saved row old
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at new
    rcases new with equal | equal
    · subst row
      exact ⟨parent,rfl,Or.inr ⟨cursor,index,rfl,afterOwned,afterTyped⟩⟩
    · subst row
      exact ⟨child,rfl,Or.inl rfl⟩

theorem sourceRebuildSemanticPendingRows_exitClock {V : Type u}
    {layout : GraphSourceLayout (Option V)} {before after : OwnedHeap}
    {tree children intervals reverse allsources : Nat} {node time : Int} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (semantic : SourceRebuildSemanticPendingRows before layout allsources rows)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceRebuildSemanticPendingRows after layout allsources rows := by
  intro row member
  obtain ⟨semanticNode,label,none | ⟨address,index,equal,owned,typed⟩⟩ := semantic row member
  · exact ⟨semanticNode,label,Or.inl none⟩
  · obtain ⟨afterOwned,afterTyped⟩ := exitPrivateArrayFrame storage owned typed run
    exact ⟨semanticNode,label,Or.inr ⟨address,index,equal,afterOwned,afterTyped⟩⟩

end LNF.Reducible.DfsD3
