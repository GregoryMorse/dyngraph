module

public import LNF.Reducible.SourceRebuildSemanticRootEntry

public section

/-! Semantic row shape reads actual pending labels and cursor payloads.
    Actual pop and preparation transport this invariant, independently of debt. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

@[expose] def SourceRebuildSemanticPendingRow {V : Type u} (state : OwnedHeap)
    (layout : GraphSourceLayout (Option V)) (allsources : Nat) (row : RebuildPendingRow) : Prop :=
  ∃ node : Option V, row.2.1 = layout.label node ∧
    (row.2.2 = .none ∨ ∃ address index, row.2.2 = .reference address ∧
      state.owners address = some (.privateStorage 11) ∧
      state.heap address = some (.array [sourceRebuildSemanticReceiver layout allsources node,.integer index]))

@[expose] def SourceRebuildSemanticPendingRows {V : Type u} (state : OwnedHeap)
    (layout : GraphSourceLayout (Option V)) (allsources : Nat) (rows : List RebuildPendingRow) : Prop :=
  ∀ row ∈ rows, SourceRebuildSemanticPendingRow state layout allsources row

theorem sourceRebuildSemanticPendingRow_popFrame {V : Type u}
    {layout : GraphSourceLayout (Option V)} {before : OwnedHeap} {after : Heap}
    {stack allsources : Nat} {value : Value}
    (owned : before.owners stack = some privateStackRole)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    ∀ row, SourceRebuildSemanticPendingRow ⟨after,before.owners⟩ layout allsources row ↔
      SourceRebuildSemanticPendingRow before layout allsources row := by
  have frame : ∀ address, before.owners address = some (.privateStorage 11) → after address = before.heap address := by
    intro address cursorOwned
    exact callerArrayPop_addressFrame
      (storage_roles_separate before.owners address stack (.privateStorage 11) privateStackRole cursorOwned owned (by decide)) run
  intro row
  constructor
  · rintro ⟨node,label,none | ⟨address,index,equal,cursorOwned,typed⟩⟩
    · exact ⟨node,label,Or.inl none⟩
    · exact ⟨node,label,Or.inr ⟨address,index,equal,cursorOwned,by simpa only [frame address cursorOwned] using typed⟩⟩
  · rintro ⟨node,label,none | ⟨address,index,equal,cursorOwned,typed⟩⟩
    · exact ⟨node,label,Or.inl none⟩
    · exact ⟨node,label,Or.inr ⟨address,index,equal,cursorOwned,by simpa only [frame address cursorOwned] using typed⟩⟩

theorem sourceRebuildSemanticPendingRows_pop {V : Type u}
    {layout : GraphSourceLayout (Option V)} {before : OwnedHeap} {after : Heap}
    {stack allsources : Nat} {rows : List RebuildPendingRow} {value pre : Value} {node : Int}
    (pending : SourceRebuildPendingStack before stack rows)
    (semantic : SourceRebuildSemanticPendingRows before layout allsources rows)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after))
    (nodeRead : readSubscript after value (.integer 0) = some (.integer node))
    (preRead : readSubscript after value (.integer 1) = some pre) :
    ∃ priorRows tuple, rows = priorRows ++ [(tuple,node,pre)] ∧ value = .reference tuple ∧
      SourceRebuildPendingStack ⟨after,before.owners⟩ stack priorRows ∧
      SourceRebuildSemanticPendingRows ⟨after,before.owners⟩ layout allsources priorRows ∧
      SourceRebuildSemanticPendingRow ⟨after,before.owners⟩ layout allsources (tuple,node,pre) := by
  obtain ⟨priorRows,tuple,decomposition,equal,afterPending,cursor⟩ :=
    sourceRebuildPendingStack_pop pending run nodeRead preRead
  have frame := sourceRebuildSemanticPendingRow_popFrame (layout := layout) (allsources := allsources) pending.owned run
  refine ⟨priorRows,tuple,decomposition,equal,afterPending,?_,?_⟩
  · intro row member
    exact (frame row).mpr (semantic row (by simp [decomposition,member]))
  · exact (frame _).mpr (semantic _ (by simp [decomposition]))

theorem sourceRebuildSemanticPendingRows_prepare {V : Type u}
    {layout : GraphSourceLayout (Option V)} {before after : OwnedHeap}
    {intervals reverse graph allsources visited : Nat} {node time nextTime : Int}
    {pre prepared : Value} {rows : List RebuildPendingRow}
    (semantic : SourceRebuildSemanticPendingRows before layout allsources rows)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
      before prepared nextTime after) :
    SourceRebuildSemanticPendingRows after layout allsources rows := by
  intro row member
  obtain ⟨semanticNode,label,none | ⟨address,index,equal,owned,typed⟩⟩ := semantic row member
  · exact ⟨semanticNode,label,Or.inl none⟩
  · obtain ⟨afterOwned,afterTyped⟩ := sourceRebuildPrepare_existingCursorFrame owned typed run
    exact ⟨semanticNode,label,Or.inr ⟨address,index,equal,afterOwned,afterTyped⟩⟩

theorem sourceRebuildSemanticPendingRows_nativeNext {V : Type u}
    {layout : GraphSourceLayout (Option V)} {before : OwnedHeap} {after : Heap}
    {allsources cursor localIndex : Nat} {receiver : Value} {index : Int} {result : Option Int}
    {rows : List RebuildPendingRow}
    (semantic : SourceRebuildSemanticPendingRows before layout allsources rows)
    (typed : before.heap cursor = some (.array [receiver,.integer index]))
    (run : SourceRebuildNextRun none (.reference cursor) localIndex before.heap result after) :
    SourceRebuildSemanticPendingRows ⟨after,before.owners⟩ layout allsources rows := by
  have arrayFrame : ∀ address values, address ≠ cursor → before.heap address = some (.array values) →
      after address = some (.array values) := by
    intro address values separate addressTyped
    cases run with
    | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
      rw [arraySet_result typed advance]
      exact (replaceObject_other _ _ _ _ separate).trans addressTyped
    | nativeDone => exact addressTyped
    | sortedYield mode => cases mode
    | sortedDone mode => cases mode
  intro row member
  obtain ⟨node,label,none | ⟨address,rowIndex,equal,owned,rowTyped⟩⟩ := semantic row member
  · exact ⟨node,label,Or.inl none⟩
  · by_cases same : address = cursor
    · subst address
      have sameReceiver : receiver = sourceRebuildSemanticReceiver layout allsources node :=
        (List.cons.inj (Object.array.inj (Option.some.inj (typed.symm.trans rowTyped)))).1
      refine ⟨node,label,Or.inr ⟨cursor,(if result = none then index else index + 1),equal,owned,?_⟩⟩
      simpa only [sameReceiver] using sourceRebuildNativeNext_cursorContents typed run
    · exact ⟨node,label,Or.inr ⟨address,rowIndex,equal,owned,arrayFrame _ _ same rowTyped⟩⟩

end LNF.Reducible.DfsD3
