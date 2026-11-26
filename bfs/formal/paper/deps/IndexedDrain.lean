module
public import StoredCutRestore

@[expose] public section

/-! Empty the live indexed partition by actual front removals. The linked
stores are retained, including inactive records; no whole-store reset or
replacement is executed. The supplied list is only a stopping budget. -/
namespace DynamicLexBFS.IndexedDrain
open IndexedRefinement
variable {α : Type} [DecidableEq α]

def drain : List α → State α → State α × Nat
  | [], state => (state,0)
  | _ :: budget, state =>
    let popped := IndexedFront.pop state
    match popped.1 with
    | none => (popped.2.1,popped.2.2)
    | some _ =>
      let out := drain budget popped.2.1
      (out.1,popped.2.2+out.2+1)

theorem drain_empty (budget : List α) (state : State α) (cells : Nat → List α)
    (hr : Valid state cells []) : (drain budget state).1 = state := by
  cases budget <;> simp [drain,IndexedFront.pop_empty state cells hr]

theorem after_mass (state : State α) (cells : Nat → List α) (c : Nat) (cs : List Nat)
    (v : α) (vs : List α) (hr : Valid state cells (c :: cs)) (hc : cells c = v :: vs) :
    (((IndexedFront.afterOrder c cs vs).map (IndexedOwners.eraseMembers cells c v)).flatten).length + 1 =
      (((c :: cs).map cells).flatten).length := by
  have hn : c ∉ cs := (List.nodup_cons.mp (List.nodup_cons.mp hr.outer.1).2).1
  have hmap : cs.map (IndexedOwners.eraseMembers cells c v) = cs.map cells := by
    apply List.map_congr_left
    intro d hd
    have he : d ≠ c := fun he => hn (he ▸ hd)
    simp [IndexedOwners.eraseMembers,he]
  by_cases he : vs = []
  · simp [IndexedFront.afterOrder,he,hmap,hc]
  · simp [IndexedFront.afterOrder,he,IndexedOwners.eraseMembers,hc,hmap]

omit [DecidableEq α] in
theorem empty_of_mass (state : State α) (cells : Nat → List α) (order : List Nat)
    (hr : Valid state cells order) (hm : ((order.map cells).flatten).length = 0) :
    Valid state (fun _ => []) [] := by
  have ho : order = [] := by
    cases order with
    | nil => rfl
    | cons c cs =>
      have hp := List.length_pos_iff.mpr ((hr.live c).mpr (by simp))
      simp only [List.map_cons,List.flatten_cons,List.length_append] at hm
      omega
  have hc : cells = (fun _ => []) := by
    funext c
    by_cases he : cells c = []
    · exact he
    · have hh := (hr.live c).mp he
      simp [ho] at hh
  simpa only [ho,hc] using hr

theorem drain_correct_cost (budget : List α) (state : State α) (cells : Nat → List α) (order : List Nat)
    (hr : Valid state cells order) (hb : ((order.map cells).flatten).length ≤ budget.length) :
    Valid (drain budget state).1 (fun _ => []) [] ∧
      (drain budget state).2 ≤ 18 * ((order.map cells).flatten).length + 2 := by
  induction budget generalizing state cells order with
  | nil =>
    exact ⟨empty_of_mass state cells order hr (by simpa using hb),by simp [drain]⟩
  | cons _ budget ih =>
    cases order with
    | nil =>
      have he := empty_of_mass state cells [] hr (by simp)
      simpa only [drain,IndexedFront.pop_empty state cells hr,List.map_nil,List.flatten_nil,
        List.length_nil,Nat.mul_zero,Nat.zero_add] using And.intro he (Nat.le_refl 2)
    | cons c cs =>
      have hn := (hr.live c).mpr (by simp)
      cases hc : cells c with
      | nil => exact False.elim (hn hc)
      | cons v vs =>
        have hp := IndexedFront.pop_front_correct_cost state cells c cs v vs hr hc
        have hm := after_mass state cells c cs v vs hr hc
        have hb' : (((IndexedFront.afterOrder c cs vs).map (IndexedOwners.eraseMembers cells c v)).flatten).length ≤ budget.length := by
          simp only [List.length_cons] at hb
          omega
        have hi := ih (IndexedFront.pop state).2.1 (IndexedOwners.eraseMembers cells c v)
          (IndexedFront.afterOrder c cs vs) hp.2.1 hb'
        refine ⟨?_,?_⟩
        · simpa only [drain,hp.1] using hi.1
        · simp only [drain,hp.1]
          have hc := hp.2.2
          have ht := hi.2
          omega

end DynamicLexBFS.IndexedDrain
