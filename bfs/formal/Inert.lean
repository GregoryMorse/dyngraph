import Boundary

namespace DynamicLexBFS.Inert
variable {α : Type}
open DynamicLexBFS

theorem reach_monotone (E F : α → α → Prop) (r v : α)
    (h : ∀ u w, E u w → F u w) (hr : Reach E r v) : Reach F r v := by
  induction hr with
  | root => exact .root
  | step _ he ih => exact .step ih (h _ _ he)

theorem unreachable_tail_insert (E : α → α → Prop) (r x y : α)
    (hx : ¬ Reach E r x) (v : α) : Reach (addArc E x y) r v ↔ Reach E r v := by
  constructor
  · intro h; induction h with
    | root => exact .root
    | @step u v _ he ih =>
      rcases he with old | ⟨rfl, _⟩
      · exact .step ih old
      · exact False.elim (hx ih)
  · exact reach_monotone E (addArc E x y) r v (fun _ _ h => Or.inl h)

theorem unreachable_tail_delete (E : α → α → Prop) (r x y : α)
    (hx : ¬ Reach E r x) (v : α) : Reach (removeArc E x y) r v ↔ Reach E r v := by
  constructor
  · exact reach_monotone (removeArc E x y) E r v (fun _ _ h => h.1)
  · intro h; induction h with
    | root => exact .root
    | @step u v hru he ih =>
      refine .step ih ⟨he, ?_⟩
      rintro ⟨rfl, _⟩; exact hx hru

theorem self_loop_insert (E : α → α → Prop) (r x v : α) :
    Reach (addArc E x x) r v ↔ Reach E r v := by
  constructor
  · intro h; induction h with
    | root => exact .root
    | step _ he ih =>
      rcases he with old | ⟨rfl, rfl⟩
      · exact .step ih old
      · exact ih
  · exact reach_monotone E (addArc E x x) r v (fun _ _ h => Or.inl h)

theorem self_loop_delete (E : α → α → Prop) (r x v : α) :
    Reach (removeArc E x x) r v ↔ Reach E r v := by
  classical
  constructor
  · exact reach_monotone (removeArc E x x) E r v (fun _ _ h => h.1)
  · intro h; induction h with
    | root => exact .root
    | @step u v _ he ih =>
      by_cases hl : u = x ∧ v = x
      · obtain ⟨rfl, rfl⟩ := hl; exact ih
      · exact .step ih ⟨he, hl⟩

/-- Deleting an arc cannot lose reachability if its head has an alternative
root path in the updated graph. This isolates the backward-arc obligation. -/
theorem delete_with_alternative_head (E : α → α → Prop) (r x y : α)
    (hy : Reach (removeArc E x y) r y) (v : α) :
    Reach (removeArc E x y) r v ↔ Reach E r v := by
  classical
  constructor
  · exact reach_monotone (removeArc E x y) E r v (fun _ _ h => h.1)
  · intro h; induction h with
    | root => exact .root
    | @step u v _ he ih =>
      by_cases hxy : u = x ∧ v = y
      · obtain ⟨_, rfl⟩ := hxy; exact hy
      · exact .step ih ⟨he, hxy⟩

end DynamicLexBFS.Inert
