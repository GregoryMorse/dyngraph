module
public import CandidateCertificate

@[expose] public section

namespace DynamicLexBFS.CandidateBounds
open CandidateTree CandidateCertificate
variable {α : Type} [DecidableEq α]

theorem order_length (E : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : Completion.RootedOrder E r V order) :
    order.length ≤ V.length := by
  have hne : order ≠ [] := by
    intro he
    have hp := ho.1
    simp only [he,List.head?_nil] at hp
    cases hp
  have hready := Completion.ready_prefix E r V order hr hn hne ho.2.2.2
  exact ho.2.1.length_le_of_subset hready.subset

theorem promised_charge (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (C : Input α) (K : Nat)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Completion.Closed E V)
    (ho : Completion.RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w=true) (hs : ∀ v, (succ v).Nodup)
    (hw : TreeCompare.weight (forget C.tree) ≤ K*(V.length+Size.arcs E V+1))
    (hm : C.leaf.length+C.rest.length+C.residue.length ≤ K*(V.length+Size.arcs E V+1)) :
    (check succ r V order C).2 ≤ (62*K+135)*(V.length+Size.arcs E V+1) := by
  have hb := (check_correct_cost E succ r V order C hr hn hc ho ha hs).2
  have hl := order_length E r V order hr hn ho
  have hwm := Nat.mul_le_mul_left 54 hw
  have hmm := Nat.mul_le_mul_left 8 hm
  calc
    (check succ r V order C).2 ≤
        62*(K*(V.length+Size.arcs E V+1))+135*(V.length+Size.arcs E V+1) := by omega
    _ = (62*K+135)*(V.length+Size.arcs E V+1) := by
      simp only [Nat.add_mul,Nat.mul_assoc]

end DynamicLexBFS.CandidateBounds
