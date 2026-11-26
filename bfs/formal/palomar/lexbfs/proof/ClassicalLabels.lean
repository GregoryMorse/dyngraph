module
public import Completion

@[expose] public section

/-! Classical search is defined by complete coverage and chronological label
maximality. Component decomposition is not part of this definition. -/
namespace DynamicLexBFS.ClassicalLabels
variable {α : Type}

def Labels (E : α → α → Bool) : List α → List α → Prop
  | _, [] => True
  | seen, v :: vs =>
      (∀ w ∈ v :: vs, Partition.better E seen w v = false) ∧
      Labels E (seen ++ [v]) vs

def ClassicalOrder (E : α → α → Bool) (V order : List α) : Prop :=
  order.Perm V ∧ Labels E [] order

theorem suffix (E : α → α → Bool) (seen pre post : List α)
    (h : Labels E seen (pre ++ post)) : Labels E (seen ++ pre) post := by
  induction pre generalizing seen with
  | nil => simpa using h
  | cons v vs ih =>
    have ht := ih (seen ++ [v]) h.2
    simpa only [List.append_assoc, List.singleton_append] using ht

theorem prefix_part (E : α → α → Bool) (seen pre post : List α)
    (h : Labels E seen (pre ++ post)) : Labels E seen pre := by
  induction pre generalizing seen with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih (seen ++ [v]) h.2⟩
    intro w hw
    exact h.1 w (List.mem_append_left post hw)

theorem better_zero_left (E : α → α → Bool) (seen : List α) (w v : α)
    (hz : ∀ p ∈ seen, E p w = false) : Partition.better E seen w v = false := by
  induction seen with
  | nil => rfl
  | cons p ps ih =>
    have hp := hz p (by simp)
    have ht := ih (fun q hq => hz q (by simp [hq]))
    cases he : E p v <;> simp [Partition.better, hp, he, ht]

theorem better_zero_prefix (E : α → α → Bool) (old seen : List α) (w v : α)
    (hw : ∀ p ∈ old, E p w = false) (hv : ∀ p ∈ old, E p v = false) :
    Partition.better E (old ++ seen) w v = Partition.better E seen w v := by
  induction old with
  | nil => rfl
  | cons p ps ih =>
    have hpw := hw p (by simp)
    have hpv := hv p (by simp)
    simpa [Partition.better, hpw, hpv] using
      ih (fun q hq => hw q (by simp [hq])) (fun q hq => hv q (by simp [hq]))

theorem zero_prefix (E : α → α → Bool) (old seen order : List α)
    (hz : ∀ p ∈ old, ∀ w ∈ order, E p w = false) :
    Labels E (old ++ seen) order ↔ Labels E seen order := by
  induction order generalizing seen with
  | nil => rfl
  | cons v vs ih =>
    have ht := ih (seen ++ [v]) (fun p hp w hw => hz p hp w (by simp [hw]))
    have he : ∀ w ∈ v :: vs,
        Partition.better E (old ++ seen) w v = Partition.better E seen w v := by
      intro w hw
      exact better_zero_prefix E old seen w v
        (fun p hp => hz p hp w hw) (fun p hp => hz p hp v (by simp))
    simp only [Labels, List.append_assoc, ht]
    constructor
    · rintro ⟨hm, htail⟩
      refine ⟨?_, htail⟩
      intro w hw
      rw [← he w hw]
      exact hm w hw
    · rintro ⟨hm, htail⟩
      refine ⟨?_, htail⟩
      intro w hw
      rw [he w hw]
      exact hm w hw

theorem append_of_zero (E : α → α → Bool) (seen pre post : List α)
    (hp : Labels E seen pre) (hq : Labels E (seen ++ pre) post)
    (hz : ∀ p ∈ seen ++ pre, ∀ w ∈ post, E p w = false) :
    Labels E seen (pre ++ post) := by
  induction pre generalizing seen with
  | nil => simpa using hq
  | cons v vs ih =>
    refine ⟨?_, ?_⟩
    · intro w hw
      rcases List.mem_append.mp (show w ∈ (v :: vs) ++ post from hw) with hw | hw
      · exact hp.1 w hw
      · exact better_zero_left E seen w v
          (fun p hps => hz p (List.mem_append_left (v :: vs) hps) w hw)
    · apply ih (seen ++ [v]) hp.2
      · simpa only [List.append_assoc, List.singleton_append] using hq
      · simpa only [List.append_assoc, List.singleton_append] using hz

end DynamicLexBFS.ClassicalLabels
