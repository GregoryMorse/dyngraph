module
public import BoundaryPrefix

@[expose] public section

/-! The resume's boundary stitching, including its existing-last-entry
check. At a genuine transition the candidate exceeds every stored entry,
so the program appends exactly the event specified by the static trace. -/
namespace DynamicLexBFS.BoundaryAdvance
open BoundaryTrace BoundaryArray
variable {α : Type} [DecidableEq α]

theorem peek_ne (state : State) (values : List Nat) (bound : Nat) (hm : Model state values)
    (hb : ∀ v ∈ values, v < bound) : peek state ≠ some bound := by
  intro he
  by_cases hc : state.count = 0
  · have hn := (count_zero state values hm).mp hc
    subst values
    rw [peek_empty state hm] at he
    cases he
  · obtain ⟨v,hv,hmem⟩ := peek_member state values hm (by omega)
    have heq : v = bound := Option.some.inj (hv.symm.trans he)
    have hh := hb v hmem
    omega

def step (r : α) (levels : α → Nat) (state : State) (prev : α) (t : Nat) (v : α) : State × Nat :=
  if changeLevel r levels prev v then
    if peek state = some (t-1) then (state,8) else
    let grown := push state (t-1)
    (grown.1,grown.2+8)
  else (state,4)

theorem step_correct_cost (r : α) (levels : α → Nat) (pre : List α) (v : α) (state : State)
    (hr : pre.head? = some r) (hm : Model state (build r levels pre)) :
    Model (step r levels state (last r pre) (pre.length+1) v).1 (build r levels (pre ++ [v])) ∧
      (step r levels state (last r pre) (pre.length+1) v).2 ≤ 12 := by
  have hn : pre ≠ [] := by intro he; subst pre; cases hr
  have hbuild := build_append r levels pre [v] hn
  simp only [events,List.append_nil,Nat.add_sub_cancel] at hbuild
  by_cases hc : changeLevel r levels (last r pre) v = true
  · have hlong := BoundaryPrefix.change_long r levels pre v hr hc
    have hpeek := peek_ne state (build r levels pre) pre.length hm (build_upper r levels pre hlong)
    have hp := push_correct_cost state (build r levels pre) pre.length hm
    simp only [step,ite_eq_left hc,Nat.add_sub_cancel,ite_eq_right hpeek]
    constructor
    · rw [hbuild,ite_eq_left hc]
      exact hp.1
    · rw [hp.2]
      omega
  · simp only [step,ite_eq_right hc]
    constructor
    · rw [hbuild,ite_eq_right hc,List.append_nil]
      exact hm
    · omega

end DynamicLexBFS.BoundaryAdvance
