module
public import Completion

@[expose] public section

/-! Equality of chronological labels and its exact relation to the strict
comparison used by replay. No ordering of a cell's members is required. -/
namespace DynamicLexBFS.EqualLabels
variable {α : Type}

def SameLabel (E : α → α → Bool) (seen : List α) (u v : α) : Prop :=
  ∀ p ∈ seen, E p u = E p v

theorem same_cons (E : α → α → Bool) (p : α) (ps : List α) (u v : α) :
    SameLabel E (p :: ps) u v ↔ E p u = E p v ∧ SameLabel E ps u v := by
  simp only [SameLabel, List.mem_cons, forall_eq_or_imp]

theorem same_refl (E : α → α → Bool) (seen : List α) (v : α) :
    SameLabel E seen v v := fun _ _ => rfl

theorem same_symm (E : α → α → Bool) (seen : List α) (u v : α)
    (h : SameLabel E seen u v) : SameLabel E seen v u :=
  fun p hp => (h p hp).symm

theorem same_trans (E : α → α → Bool) (seen : List α) (u v w : α)
    (huv : SameLabel E seen u v) (hvw : SameLabel E seen v w) :
    SameLabel E seen u w := fun p hp => (huv p hp).trans (hvw p hp)

theorem same_iff_comparisons (E : α → α → Bool) (seen : List α) (u v : α) :
    SameLabel E seen u v ↔
      Partition.better E seen u v = false ∧ Partition.better E seen v u = false := by
  induction seen with
  | nil => simp [SameLabel, Partition.better]
  | cons p ps ih =>
    rw [same_cons]
    cases hu : E p u <;> cases hv : E p v <;>
      simp [Partition.better, hu, hv, ih]

theorem replace_left (E : α → α → Bool) (seen : List α) (u v w : α)
    (h : SameLabel E seen u v) :
    Partition.better E seen u w = Partition.better E seen v w := by
  induction seen with
  | nil => rfl
  | cons p ps ih =>
    have hs := (same_cons E p ps u v).mp h
    simp only [Partition.better, hs.1, ih hs.2]

theorem replace_right (E : α → α → Bool) (seen : List α) (u v w : α)
    (h : SameLabel E seen u v) :
    Partition.better E seen w u = Partition.better E seen w v := by
  induction seen with
  | nil => rfl
  | cons p ps ih =>
    have hs := (same_cons E p ps u v).mp h
    simp only [Partition.better, hs.1, ih hs.2]

end DynamicLexBFS.EqualLabels
