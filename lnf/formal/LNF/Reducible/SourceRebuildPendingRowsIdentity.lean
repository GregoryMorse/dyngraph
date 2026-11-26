module

import LNF.Reducible.SourceRebuildPopPendingDistinct
public import LNF.Reducible.SourceRebuildWhileConstructedKeys

public section

/-! Actual tuple addresses and deterministic tuple payloads identify row lists. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem rows_eq {heap : Heap} {left right : List RebuildPendingRow}
    (leftTyped : ∀ row ∈ left, heap row.1 = some (.array [.integer row.2.1,row.2.2]))
    (rightTyped : ∀ row ∈ right, heap row.1 = some (.array [.integer row.2.1,row.2.2]))
    (encoded : left.map (fun row => Value.reference row.1) =
      right.map (fun row => Value.reference row.1)) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simpa using encoded
  | cons first rest ih =>
    cases right with
    | nil => simp at encoded
    | cons second tail =>
      obtain ⟨addressEq,tailEq⟩ := List.cons.inj encoded
      have tupleEq : first.1 = second.1 := Value.reference.inj addressEq
      have leftHeap := leftTyped first (by simp)
      have rightHeap := rightTyped second (by simp)
      rw [← tupleEq] at rightHeap
      have payload := leftHeap.symm.trans rightHeap
      have components := List.cons.inj (Object.array.inj (Option.some.inj payload))
      have pairEq : first.2 = second.2 :=
        Prod.ext (Value.integer.inj components.1) (List.cons.inj components.2).1
      have firstEq := Prod.ext tupleEq pairEq
      have restEq := ih (fun row member => leftTyped row (by simp [member]))
        (fun row member => rightTyped row (by simp [member])) tailEq
      rw [firstEq,restEq]

theorem sourceRebuildPendingStack_rows_eq {state : OwnedHeap} {stack : Nat}
    {left right : List RebuildPendingRow}
    (leftPending : SourceRebuildPendingStack state stack left)
    (rightPending : SourceRebuildPendingStack state stack right) : left = right := by
  exact rows_eq (fun row member => (leftPending.tuples row member).2)
    (fun row member => (rightPending.tuples row member).2)
    (Object.array.inj (Option.some.inj (leftPending.contents.symm.trans rightPending.contents)))

end LNF.Reducible.DfsD3
