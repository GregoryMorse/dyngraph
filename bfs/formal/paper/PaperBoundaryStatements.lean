module
public import StoredUpdateBound
public import PaperReplayCharacterization

@[expose] public section

/-! Direct statements for the event budget and the four-point
conventions. The registered universe includes isolated endpoints. -/
namespace DynamicLexBFS.PaperBoundaryStatements
open Completion History Relabel

theorem both_suffix_event_bounds {α : Type} [DecidableEq α]
    (E F : α → α → Bool) (r : α) (V pre oldTail newTail : List α)
    (old new : Tree α) (hr : r∈V) (unique : V.Nodup) (nonempty : pre≠[])
    (oldOrder : RootedOrder E r V (pre++oldTail))
    (newOrder : RootedOrder F r V (pre++newTail))
    (oldRecord : Equiv old (run E 1 (pre++oldTail) (Size.initial r V)))
    (newRecord : Equiv new (run F 1 (pre++newTail) (Size.initial r V))) :
    let touched := remaining V pre
    EventCharge.laterEvents pre.length old ≤ touched.length+Size.weight (Size.degree E V) touched ∧
    EventCharge.laterEvents pre.length new ≤ touched.length+Size.weight (Size.degree F V) touched :=
  ⟨StoredUpdateBound.old_event_bound E r V pre oldTail old hr unique nonempty oldOrder oldRecord,
   StoredUpdateBound.old_event_bound F r V pre newTail new hr unique nonempty newOrder newRecord⟩

private theorem empty_four_point (r : Nat) (order : List Nat) :
    Order.FourPoint (graph (fun _ _ => false) r order) order.length := by
  intro a b c hcb hba ha hit _
  simp [graph] at hit

private theorem empty_reachable (v : Nat) (seen : Reachable (fun (_ _ : Nat) => false) 0 v) : v=0 := by
  cases seen with
  | root => rfl
  | step _ edge => contradiction

theorem four_point_without_order_conventions :
    let E : Nat → Nat → Bool := fun _ _ => false
    (Order.FourPoint (graph E 0 [1,0]) 2 ∧ ¬ RootedOrder E 0 [0,1] [1,0]) ∧
    (Order.FourPoint (graph E 0 [0,1]) 2 ∧ ¬ RootedOrder E 0 [0,1] [0,1]) := by
  refine ⟨⟨empty_four_point 0 [1,0],?_⟩,⟨empty_four_point 0 [0,1],?_⟩⟩
  · intro rooted
    have head := rooted.1
    simp at head
  · intro rooted
    have h := empty_reachable 1 ((rooted.2.2.1 1).mpr (by simp))
    contradiction

end DynamicLexBFS.PaperBoundaryStatements
