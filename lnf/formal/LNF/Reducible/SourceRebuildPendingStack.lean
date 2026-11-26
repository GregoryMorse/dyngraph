module

public import LNF.Reducible.SourceRebuildScanTupleFrame

public section

/-! Pending stack rows bind actual tuple objects and native cursor objects.
    These local invariants are not global traversal coverage certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

abbrev RebuildPendingRow := Nat × Int × Value

@[expose] def SourceRebuildPendingCursor (state : OwnedHeap) (pre : Value) : Prop :=
  pre = .none ∨ ∃ address receiver index,
    pre = .reference address ∧ state.owners address = some (.privateStorage 11) ∧
      state.heap address = some (.array [receiver,.integer index])

structure SourceRebuildPendingStack (state : OwnedHeap) (stack : Nat)
    (rows : List RebuildPendingRow) : Prop where
  owned : state.owners stack = some privateStackRole
  contents : state.heap stack = some (.array (rows.map fun row => .reference row.1))
  tuples : ∀ row ∈ rows, state.owners row.1 = some (.privateStorage 12) ∧
    state.heap row.1 = some (.array [.integer row.2.1,row.2.2])
  cursors : ∀ row ∈ rows, SourceRebuildPendingCursor state row.2.2

theorem sourceRebuildPendingStack_empty {state : OwnedHeap} {stack : Nat}
    (owned : state.owners stack = some privateStackRole)
    (typed : state.heap stack = some (.array [])) :
    SourceRebuildPendingStack state stack [] :=
  ⟨owned,typed,by simp,by simp⟩

theorem sourceRebuildPendingStack_push {before after : OwnedHeap}
    {stack : Nat} {rows : List RebuildPendingRow} {node : Int} {pre : Value}
    (live : StorageLive before)
    (pending : SourceRebuildPendingStack before stack rows)
    (cursor : SourceRebuildPendingCursor before pre)
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    ∃ tuple, SourceRebuildPendingStack after stack (rows ++ [(tuple,node,pre)]) := by
  obtain ⟨tuple,separate,tupleOwner,tupleTyped,stackTyped⟩ :=
    sourceRebuildTuplePush_contents pending.contents run
  have stackOwner : after.owners stack = some privateStackRole := by
    cases run with
    | push allocate append => exact (allocateOwned_old_frame live pending.owned allocate).2.trans pending.owned
  have cursorFrame : ∀ value, SourceRebuildPendingCursor before value → SourceRebuildPendingCursor after value := by
    intro value valid
    rcases valid with none | ⟨address,receiver,index,equal,owned,typed⟩
    · exact Or.inl none
    · obtain ⟨afterOwner,afterTyped⟩ := sourceRebuildTuplePush_privateCursor live pending.owned owned typed run
      exact Or.inr ⟨address,receiver,index,equal,afterOwner,afterTyped⟩
  refine ⟨tuple,stackOwner,by simpa using stackTyped,?_,?_⟩
  · intro row member
    rcases List.mem_append.mp member with old | new
    · obtain ⟨owned,typed⟩ := pending.tuples row old
      exact sourceRebuildTuplePush_existingTupleFrame live pending.owned owned typed run
    · have equal : row = (tuple,node,pre) := by simpa using new
      subst row
      exact ⟨tupleOwner,tupleTyped⟩
  · intro row member
    rcases List.mem_append.mp member with old | new
    · exact cursorFrame _ (pending.cursors row old)
    · have equal : row = (tuple,node,pre) := by simpa using new
      subst row
      exact cursorFrame pre cursor

theorem sourceRebuildPendingStack_pop {before : OwnedHeap} {after : Heap}
    {stack : Nat} {rows : List RebuildPendingRow} {value : Value} {node : Int} {pre : Value}
    (pending : SourceRebuildPendingStack before stack rows)
    (run : arrayPopLast before.heap (.reference stack) = some (value,after))
    (nodeRead : readSubscript after value (.integer 0) = some (.integer node))
    (preRead : readSubscript after value (.integer 1) = some pre) :
    ∃ priorRows tuple, rows = priorRows ++ [(tuple,node,pre)] ∧ value = .reference tuple ∧
      SourceRebuildPendingStack ⟨after,before.owners⟩ stack priorRows ∧
      SourceRebuildPendingCursor ⟨after,before.owners⟩ pre := by
  cases reversed : rows.reverse with
  | nil =>
    have empty : rows = [] := by simpa using congrArg List.reverse reversed
    subst rows
    simp [arrayPopLast,pending.contents] at run
  | cons row rest =>
    have decomposition : rows = rest.reverse ++ [row] := by
      simpa using congrArg List.reverse reversed
    have stackTyped : before.heap stack = some (.array
        ((rest.reverse.map fun entry : RebuildPendingRow => Value.reference entry.1) ++ [.reference row.1])) := by
      simpa [decomposition] using pending.contents
    have result : value = .reference row.1 ∧ after = replaceObject before.heap stack
        (.array (rest.reverse.map fun entry : RebuildPendingRow => Value.reference entry.1)) := by
      simpa [arrayPopLast,stackTyped] using run.symm
    rcases result with ⟨rfl,rfl⟩
    have member : row ∈ rows := by simp [decomposition]
    obtain ⟨rowOwner,rowTyped⟩ := pending.tuples row member
    have rowSeparate := storage_roles_separate before.owners row.1 stack (.privateStorage 12)
      privateStackRole rowOwner pending.owned (by decide)
    have rowAfter := (replaceObject_other before.heap stack row.1
      (.array (rest.reverse.map fun entry : RebuildPendingRow => Value.reference entry.1)) rowSeparate).trans rowTyped
    simp only [readSubscript,rowAfter] at nodeRead preRead
    have nodeEqual : row.2.1 = node := by simpa using nodeRead
    have preEqual : row.2.2 = pre := by simpa using preRead
    have rowEqual : row = (row.1,node,pre) := by
      apply Prod.ext
      · rfl
      · exact Prod.ext nodeEqual preEqual
    have cursorFrame : ∀ value, SourceRebuildPendingCursor before value →
        SourceRebuildPendingCursor ⟨replaceObject before.heap stack
          (.array (rest.reverse.map fun entry : RebuildPendingRow => Value.reference entry.1)),before.owners⟩ value := by
      intro value valid
      rcases valid with none | ⟨address,receiver,index,equal,owned,typed⟩
      · exact Or.inl none
      · have separate := storage_roles_separate before.owners address stack (.privateStorage 11)
          privateStackRole owned pending.owned (by decide)
        exact Or.inr ⟨address,receiver,index,equal,owned,(replaceObject_other _ _ _ _ separate).trans typed⟩
    have prefixPending : SourceRebuildPendingStack ⟨replaceObject before.heap stack
        (.array (rest.reverse.map fun entry : RebuildPendingRow => Value.reference entry.1)),before.owners⟩ stack rest.reverse := by
      refine ⟨pending.owned,replaceObject_at _ _ _,?_,?_⟩
      · intro old oldMember
        have originalMember : old ∈ rows := by simp [decomposition,oldMember]
        obtain ⟨owned,typed⟩ := pending.tuples old originalMember
        have separate := storage_roles_separate before.owners old.1 stack (.privateStorage 12)
          privateStackRole owned pending.owned (by decide)
        exact ⟨owned,(replaceObject_other _ _ _ _ separate).trans typed⟩
      · intro old oldMember
        have originalMember : old ∈ rows := by simp [decomposition,oldMember]
        exact cursorFrame _ (pending.cursors old originalMember)
    refine ⟨rest.reverse,row.1,?_,rfl,prefixPending,?_⟩
    · rw [← rowEqual]
      exact decomposition
    · rw [← preEqual]
      exact cursorFrame _ (pending.cursors row member)

end LNF.Reducible.DfsD3
