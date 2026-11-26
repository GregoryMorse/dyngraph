module
public import Completion

@[expose] public section


/-! The suffix event charge from the manuscript, proved for actual recorded
trees. This counts newly recorded events; it does not assign constant cost
to the whole-tree functional reference implementation. -/
namespace DynamicLexBFS.EventCharge
open History Size Completion
variable {α : Type} [DecidableEq α]

def laterEvents (T : Nat) : Tree α → Nat
  | .cell _ | .done _ _ => 0
  | .branch _ t _ l r => (if T < t then 1 else 0) + laterEvents T l + laterEvents T r

omit [DecidableEq α] in
theorem bounded_no_later (T : Nat) (h : Tree α) (hb : Bounded T h) : laterEvents T h = 0 := by
  induction h with
  | cell _ => rfl
  | done _ _ => rfl
  | branch _ _ _ _ _ ihl ihr => simp only [laterEvents, ite_eq_right (Nat.not_lt.mpr hb.1), ihl hb.2.1, ihr hb.2.2]

omit [DecidableEq α] in
theorem refine_events (T t : Nat) (p : α) (A : α → Bool) (h : Tree α) :
    laterEvents T (refine p t A h) ≤ laterEvents T h + ((vertices h).filter A).length := by
  induction h with
  | cell C =>
    by_cases hh : C.filter A = []
    · simp [refine, MemberLists.record, hh, embed, laterEvents]
    · have hlen : 0 < (C.filter A).length := List.length_pos_iff.mpr hh
      simp only [refine, MemberLists.record, ite_eq_right hh, embed, laterEvents, vertices]
      split <;> omega
  | done _ _ => simp [refine, laterEvents]
  | branch _ _ _ _ _ ihl ihr =>
    simp only [refine, laterEvents, vertices, List.filter_append, List.length_append]
    omega

theorem pop_events (T t : Nat) (v : α) (h : Tree α) :
    laterEvents T (pop v t h) ≤ laterEvents T h + (vertices h).count v := by
  induction h with
  | cell C =>
    simp only [pop]
    split
    · rename_i hv
      have hc : 0 < C.count v := List.count_pos_iff.mpr hv
      split <;> simp only [laterEvents, vertices] <;> (try split) <;> omega
    · omega
  | done _ _ => simp [pop, laterEvents]
  | branch _ _ _ _ _ ihl ihr =>
    simp only [pop, laterEvents, vertices, List.count_append]
    omega

theorem step_events (T t : Nat) (E : α → α → Bool) (v : α) (h : Tree α)
    (hn : (vertices h).Nodup) :
    laterEvents T (step E v t h) ≤ laterEvents T h + 1 + degree E (vertices h) v := by
  have hr := refine_events T t v (E v) (pop v t h)
  have hp := pop_events T t v h
  have hf := ((pop_vertices v t h).filter (E v)).length_eq
  have hc := (List.nodup_iff_count.mp hn) v
  dsimp only [step, degree] at *
  omega

theorem run_events (T t : Nat) (E : α → α → Bool) (vs V : List α) (h : Tree α)
    (hn : (vertices h).Nodup) (hp : (vertices h).Perm V) :
    laterEvents T (run E t vs h) ≤ laterEvents T h + vs.length + weight (degree E V) vs := by
  induction vs generalizing t h with
  | nil => simp [run, weight]
  | cons v vs ih =>
    have hstep := step_vertices E v t h
    have hi := ih (t+1) (step E v t h) (hstep.symm.nodup hn) (hstep.trans hp)
    have hs := step_events T t E v h hn
    have hd := (hp.filter (E v)).length_eq
    change degree E (vertices h) v = degree E V v at hd
    simp only [run, weight, List.map_cons, List.sum_cons, List.length_cons]
    dsimp only [weight] at hi
    omega

/-- All resumed pivots lie in U; each distinct pivot pays for one pop event
and its outgoing arcs. Old residue is allowed in U, without an old parent. -/
theorem suffix_event_charge (T t : Nat) (E : α → α → Bool) (vs V U : List α) (h : Tree α)
    (hb : Bounded T h) (hn : (vertices h).Nodup) (hp : (vertices h).Perm V)
    (hv : vs.Nodup) (hu : vs ⊆ U) :
    laterEvents T (run E t vs h) ≤ U.length + weight (degree E V) U := by
  have hrun := run_events T t E vs V h hn hp
  have hz := bounded_no_later T h hb
  have hl := hv.length_le_of_subset hu
  have hw := weight_subset (degree E V) vs U hv hu
  omega

end DynamicLexBFS.EventCharge
