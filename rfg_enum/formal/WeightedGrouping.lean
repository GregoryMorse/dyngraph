module
public import SelectedCounting
public import SigmaCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

theorem sum_map_zero_weights (labels : List A) : (labels.map (fun _ => (0 : Nat))).sum = 0 := by
  induction labels with
  | nil => rfl
  | cons _ labels ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih

theorem sum_map_add_weights (labels : List A) (first second : A → Nat) :
    (labels.map (fun a => first a + second a)).sum =
      (labels.map first).sum + (labels.map second).sum := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_map_single_weight [DecidableEq A] {labels : List A} (nodup : labels.Nodup)
    (a : A) (member : a ∈ labels) (weight : Nat) :
    (labels.map (fun b => if b = a then weight else 0)).sum = weight := by
  induction labels with
  | nil => cases member
  | cons b labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    by_cases same : b = a
    · subst b
      have allZero : (labels.map (fun b => if b = a then weight else 0)) = labels.map (fun _ => 0) := by
        apply List.map_congr_left
        intro b hb
        have different : b ≠ a := fun same => fresh (same ▸ hb)
        rw [if_neg different]
      simp only [List.map_cons, List.sum_cons, allZero, sum_map_zero_weights]
      simp
    · have remains : a ∈ labels := (List.mem_cons.mp member).resolve_left (Ne.symm same)
      simp only [List.map_cons, List.sum_cons, if_neg same, Nat.zero_add]
      exact ih tail remains

theorem sum_map_exchange (first : List A) (second : List B) (weight : A → B → Nat) :
    (first.map (fun a => (second.map (weight a)).sum)).sum =
      (second.map (fun b => (first.map (fun a => weight a b)).sum)).sum := by
  induction first with
  | nil => simp only [List.map_nil, List.sum_nil, sum_map_zero_weights]
  | cons a first ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_add_weights, ih]

theorem sum_map_indicator_filter [DecidableEq B] (labels : List A) (tag : A → B) (b : B) (weight : Nat) :
    (labels.map (fun a => if tag a = b then weight else 0)).sum =
      (labels.filter (fun a => decide (tag a = b))).length * weight := by
  induction labels with
  | nil => simp
  | cons a labels ih =>
    by_cases same : tag a = b
    · simp [same, ih, Nat.add_mul, Nat.add_comm]
    · simp [same, ih]

/-- Group a finite weighted population by an exhaustive, duplicate-free
tag listing. The population itself may have arbitrary within-tag weights. -/
theorem finite_weighted_grouping [DecidableEq B] (population : List A) (tags : FiniteListing B)
    (tag : A → B) (weight : B → Nat) :
    (population.map (fun a => weight (tag a))).sum =
      (tags.elements.map (fun b =>
        (population.filter (fun a => decide (tag a = b))).length * weight b)).sum := by
  have pointwise : ∀ a, weight (tag a) =
      (tags.elements.map (fun b => if tag a = b then weight b else 0)).sum := by
    intro a
    have changeWeight : (tags.elements.map (fun b => if tag a = b then weight b else 0)) =
        tags.elements.map (fun b => if b = tag a then weight (tag a) else 0) := by
      congr 1
      funext b
      by_cases same : tag a = b
      · subst b
        simp
      · simp [same, Ne.symm same]
    rw [changeWeight]
    exact (sum_map_single_weight tags.nodup (tag a) (tags.complete _) _).symm
  calc
    (population.map (fun a => weight (tag a))).sum =
        (population.map (fun a => (tags.elements.map (fun b => if tag a = b then weight b else 0)).sum)).sum :=
      congrArg List.sum (List.map_congr_left (fun a _ => pointwise a))
    _ = (tags.elements.map (fun b =>
        (population.map (fun a => if tag a = b then weight b else 0)).sum)).sum :=
      sum_map_exchange population tags.elements _
    _ = _ := congrArg List.sum (List.map_congr_left (fun b _ => sum_map_indicator_filter population tag b (weight b)))

end ReducibleFlow.Formal

