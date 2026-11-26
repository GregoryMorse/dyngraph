module
public import SelectiveParentView

@[expose] public section

/-! The changed head's first prefix predecessor under an arc edit.
The pivot is the last retained vertex; the earlier prefix contains no
occurrence of it. No new parent value is supplied to these results. -/
namespace DynamicLexBFS.ParentPrefixEdit
open Completion
variable {α : Type} [DecidableEq α]

theorem find_unchanged_before (ins : Bool) (E : α → α → Bool) (x y v : α) (pre : List α)
    (hx : x ∉ pre) :
    pre.find? (fun p => Dynamic.update ins E x y p v) = pre.find? (fun p => E p v) := by
  induction pre with
  | nil => rfl
  | cons p ps ih =>
    have hpx : p ≠ x := by intro he; subst p; exact hx (by simp)
    have htail : x ∉ ps := fun hh => hx (List.mem_cons_of_mem _ hh)
    have he : Dynamic.update ins E x y p v = E p v := by simp [Dynamic.update,hpx]
    simp only [List.find?_cons,he,ih htail]

theorem first_extend (E : α → α → Bool) (r v p : α) (pre tail : List α)
    (hp : ParentState.first E r pre v = some p) :
    ParentState.first E r (pre ++ tail) v = some p := by
  have hv : v ≠ r := by intro he; simp [ParentState.first,he] at hp
  simp only [ParentState.first,ite_eq_right hv] at hp ⊢
  rw [List.find?_append,hp]
  rfl

theorem insert_head (E : α → α → Bool) (r x y : α) (pre : List α)
    (hx : x ∉ pre) (hy : y ≠ r) (ha : E x y = false) :
    ParentState.first (Dynamic.update true E x y) r (pre ++ [x]) y =
      match ParentState.first E r (pre ++ [x]) y with
      | none => some x
      | some p => some p := by
  simp only [ParentState.first,ite_eq_right hy,List.find?_append]
  rw [find_unchanged_before true E x y y pre hx]
  cases hf : pre.find? (fun p => E p y) <;> simp [Dynamic.update,Dynamic.changed,ha]

theorem delete_head (E : α → α → Bool) (r x y : α) (pre : List α)
    (hx : x ∉ pre) (hy : y ≠ r) (ha : E x y = true) :
    ParentState.first (Dynamic.update false E x y) r (pre ++ [x]) y =
      if ParentState.first E r (pre ++ [x]) y = some x then none
      else ParentState.first E r (pre ++ [x]) y := by
  simp only [ParentState.first,ite_eq_right hy,List.find?_append]
  rw [find_unchanged_before false E x y y pre hx]
  cases hf : pre.find? (fun p => E p y) with
  | none => simp [Dynamic.update,Dynamic.changed,ha]
  | some p =>
    have hpx : p ≠ x := by
      intro he
      have hm := List.mem_of_find?_eq_some hf
      exact hx (he ▸ hm)
    simp [hpx]

theorem delete_no_prefix_pred (E : α → α → Bool) (r x y : α) (pre post : List α)
    (hx : x ∉ pre) (hy : y ≠ r)
    (hp : ParentState.first E r ((pre ++ [x]) ++ post) y = some x) :
    ∀ p ∈ pre ++ [x], Dynamic.update false E x y p y = false := by
  have hprefix := PrefixLevels.first_prefix_of_parent E r y x (pre ++ [x]) post hp (by simp)
  have hfind : ((pre ++ [x]) ++ post).find? (fun p => E p y) = some x := by
    simpa only [ParentState.first,ite_eq_right hy] using hp
  have ha : E x y = true := List.find?_some (p := fun p => E p y) hfind
  have hnew := delete_head E r x y pre hx hy ha
  rw [hprefix,ite_eq_left rfl] at hnew
  simp only [ParentState.first,ite_eq_right hy] at hnew
  intro p hmem
  have hh := (List.find?_eq_none.mp hnew) p hmem
  simpa using hh

end DynamicLexBFS.ParentPrefixEdit
