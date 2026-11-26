module
public import VirtualLevels

@[expose] public section

/-! Prepare a target for a new real edge: create an absent node, detach an
existing real edge, or keep an existing dummy attachment. The result is
proved from the actual input representation, including node-presence facts. -/
namespace DynamicLexBFS.VirtualPrepare
open VirtualTree VirtualTreeFacts VirtualLevels OwnedChildOwners
variable {α : Type} [DecidableEq α]

structure Prepared (r : α) (old : State α) (v : α) (new : State α) : Prop where
  valid : Model r new
  raw : new.parent v = some r
  dummy : new.rootEdge v = false
  present : new.present v = true
  parents : parent r new = writeParent (parent r old) v none
  levels : ∀ w, w ≠ v → new.level w = old.level w
  monotone : ∀ w, old.present w = true → new.present w = true

def prepare (r : α) (state : State α) (v : α) : State α × Nat :=
  match state.parent v with
  | none =>
    let added := VirtualNodes.addNode r state v
    (added.1,added.2+2)
  | some p =>
    if p ≠ r ∨ state.rootEdge v = true then
      let removed := VirtualEdges.removeEdge r state p v
      (removed.1,removed.2+4)
    else (state,4)

theorem correct_cost (r : α) (state : State α) (v : α) (hm : Model r state) (hv : v ≠ r) :
    Prepared r state v (prepare r state v).1 ∧ (prepare r state v).2 ≤ 17 := by
  cases hp : state.parent v with
  | none =>
    have hmissing : state.present v = false := by
      cases he : state.present v with
      | false => rfl
      | true =>
        obtain ⟨p,hp'⟩ := hm.present_parent v hv he
        rw [hp] at hp'
        cases hp'
    have hc := VirtualNodes.add_correct_cost r state v hm hmissing
    have hvalues := VirtualNodes.add_values r state v
    have hnone : parent r state v = none := by simp only [parent,hp]
    simp only [prepare,hp]
    constructor
    · refine ⟨hc.1,hvalues.1,?_,hvalues.2.2.1,?_,?_,?_⟩
      · exact hvalues.2.1.trans (absent_flag r state hm v hmissing)
      · exact hc.2.1.trans (clear_same (parent r state) v hnone).symm
      · intro w hw
        exact (VirtualNodes.add_frame r state v w hw).2.1
      · intro w hw
        exact flag_preserves_true state.present v w hw
    · rw [hc.2.2]
      decide
  | some p =>
    by_cases he : p ≠ r ∨ state.rootEdge v = true
    · have hreal : parent r state v = some p := by
        by_cases hpr : p = r
        · subst p
          have hf : state.rootEdge v = true := he.resolve_left (by simp)
          exact (raw_root r state hm v).mpr hf
        · exact (raw_nonroot r state v p hpr).mpr hp
      have hc := VirtualEdges.remove_correct_cost r state p v hm hreal
      have hd := VirtualEdges.remove_dummy r state p v hm hreal
      simp only [prepare,hp,ite_eq_left he]
      constructor
      · refine ⟨hc.1,hd.1,hd.2,?_,hc.2.1,?_,?_⟩
        · rw [hc.2.2.2.1]
          exact (hm.parent_present v p hp).1
        · intro w _
          exact congrFun hc.2.2.1 w
        · intro w hw
          exact (congrFun hc.2.2.2.1 w).trans hw
      · have hcost := hc.2.2.2.2
        omega
    · have hpr : p = r := by
        by_cases hh : p = r
        · exact hh
        · exact False.elim (he (Or.inl hh))
      subst p
      have hflag : state.rootEdge v = false := by
        cases hf : state.rootEdge v with
        | false => rfl
        | true => exact False.elim (he (Or.inr hf))
      have hnone := VirtualTree.dummy r state v hp hflag
      simp only [prepare,hp,ite_eq_right he]
      exact ⟨⟨hm,hp,hflag,(hm.parent_present v r hp).1,
        (clear_same (parent r state) v hnone).symm,fun _ _ => rfl,fun _ hw => hw⟩,by decide⟩

end DynamicLexBFS.VirtualPrepare
