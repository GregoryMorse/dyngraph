module
public import BoundaryTrim

@[expose] public section

/-! Instantiate end truncation with the actual old boundary trace. Only
events after the cut, and possibly the initial root boundary, are removed. -/
namespace DynamicLexBFS.BoundaryPrefix
open BoundaryTrace BoundaryArray
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem head_prefix (r : α) (pre tail : List α) (hn : pre ≠ [])
    (hr : (pre ++ tail).head? = some r) : pre.head? = some r := by
  cases pre with
  | nil => exact False.elim (hn rfl)
  | cons v vs => exact hr

omit [DecidableEq α] in
theorem head_append (r : α) (pre tail : List α) (hr : pre.head? = some r) :
    (pre ++ tail).head? = some r := by
  cases pre with
  | nil => cases hr
  | cons v vs => exact hr

omit [DecidableEq α] in
theorem root_singleton (r : α) (pre : List α) (hr : pre.head? = some r) (hn : pre.length = 1) :
    pre = [r] := by
  cases pre with
  | nil => cases hr
  | cons v vs =>
    have hv : v = r := Option.some.inj hr
    have hvs : vs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hn; omega)
    rw [hv,hvs]

theorem trim_prefix (r : α) (levels : α → Nat) (pre tail : List α) (state : State)
    (hr : pre.head? = some r) (hm : Model state (build r levels (pre ++ tail))) :
    Model (BoundaryTrim.trim state pre.length).1 (build r levels pre) ∧
      (BoundaryTrim.trim state pre.length).2 ≤ 8*tail.length+19 := by
  have hn : pre ≠ [] := by intro he; subst pre; cases hr
  by_cases hs : pre.length = 1
  · have he := root_singleton r pre hr hs
    subst pre
    have hall : ∀ k ∈ build r levels ([r] ++ tail), 1 ≤ k := by
      intro k hk
      simp only [List.singleton_append,build] at hk
      rcases List.mem_cons.mp hk with hroot | hevent
      · omega
      · have hh := events_lower r levels r 2 tail k hevent
        omega
    have hc := BoundaryTrim.trim_correct_cost state 1 [] (build r levels ([r] ++ tail))
      (by simpa only [List.nil_append] using hm) (by simp) hall
    constructor
    · simpa only [List.length_singleton,ite_true,build,events] using hc.1
    · have hcost := hc.2
      have hlen := events_length r levels r 2 tail
      simp only [List.singleton_append,build,List.length_cons] at hcost
      simp only [List.length_singleton]
      omega
  · have hpos := List.length_pos_iff.mpr hn
    have hlong : 1 < pre.length := by omega
    have hmodel : Model state (build r levels pre ++
        events r levels (last r pre) (pre.length+1) tail) := by
      rw [← build_append r levels pre tail hn]
      exact hm
    have hc := BoundaryTrim.trim_correct_cost state pre.length (build r levels pre)
      (events r levels (last r pre) (pre.length+1) tail) hmodel
      (build_upper r levels pre hlong) (by
        intro k hk
        have hh := events_lower r levels (last r pre) (pre.length+1) tail k hk
        omega)
    constructor
    · simpa only [ite_eq_right (build_nonempty r levels pre)] using hc.1
    · have hcost := hc.2
      have hlen := events_length r levels (last r pre) (pre.length+1) tail
      omega

theorem model_congr (state : State) (r : α) (levels levels' : α → Nat) (pre : List α)
    (hm : Model state (build r levels pre)) (he : ∀ v ∈ pre, levels v = levels' v) :
    Model state (build r levels' pre) := by
  rw [← build_congr r levels levels' pre he]
  exact hm

theorem change_long (r : α) (levels : α → Nat) (pre : List α) (v : α)
    (hr : pre.head? = some r) (he : changeLevel r levels (last r pre) v = true) : 1 < pre.length := by
  cases pre with
  | nil => cases hr
  | cons p ps =>
    have hp : p = r := Option.some.inj hr
    subst p
    cases ps with
    | nil => simp [last,changeLevel] at he
    | cons q qs => simp only [List.length_cons]; omega

end DynamicLexBFS.BoundaryPrefix
