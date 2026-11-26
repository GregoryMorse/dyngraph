module
public import FinitePiBoundary

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {C : Type w}

def HitAllowed (labels : List C) (hit selected : C → Prop) : Prop :=
  ∀ c, c ∈ labels → hit c → selected c

def AllHit (labels : List C) (hit : C → Prop) : Prop := ∀ c, c ∈ labels → hit c

noncomputable def SupersetSieve (labels : List C) (hit : C → Prop) : Int := by
  classical
  exact ((predicateCandidates labels).map (fun selected =>
    if HitAllowed labels hit selected then AlternatingSign (labels.length - selectionSize labels selected) else 0)).sum

theorem selection_size_bound (labels : List C) (selected : C → Prop) :
    selectionSize labels selected ≤ labels.length := by
  classical
  exact List.length_filter_le _ _

theorem hit_allowed_insert {c : C} {labels : List C} (fresh : c ∉ labels)
    (hit selected : C → Prop) :
    HitAllowed (c :: labels) hit (fun v => v = c ∨ selected v) ↔ HitAllowed labels hit selected := by
  constructor
  · intro allowed v member used
    rcases allowed v (List.mem_cons.mpr (Or.inr member)) used with same | selected
    · exact False.elim (fresh (same ▸ member))
    · exact selected
  · intro allowed v member used
    rcases List.mem_cons.mp member with same | tail
    · exact Or.inl same
    · exact Or.inr (allowed v tail used)

theorem hit_allowed_erase {c : C} {labels : List C} (fresh : c ∉ labels)
    (hit selected : C → Prop) :
    HitAllowed (c :: labels) hit (fun v => v ≠ c ∧ selected v) ↔
      ¬ hit c ∧ HitAllowed labels hit selected := by
  constructor
  · intro allowed
    exact ⟨fun used => (allowed c List.mem_cons_self used).1 rfl,
      fun v member used => (allowed v (List.mem_cons.mpr (Or.inr member)) used).2⟩
  · intro ⟨unused, allowed⟩ v member used
    rcases List.mem_cons.mp member with same | tail
    · exact False.elim (unused (same ▸ used))
    · exact ⟨fun same => fresh (same ▸ tail), allowed v tail used⟩

theorem all_hit_cons (c : C) (labels : List C) (hit : C → Prop) :
    AllHit (c :: labels) hit ↔ hit c ∧ AllHit labels hit := by
  constructor
  · intro every
    exact ⟨every c List.mem_cons_self, fun v member => every v (List.mem_cons.mpr (Or.inr member))⟩
  · intro ⟨first, every⟩ v member
    rcases List.mem_cons.mp member with same | tail
    · exact same ▸ first
    · exact every v tail

/-- The signed superset sum cancels unless every event occurs.
This proves the sieve directly on complete duplicate-free subsets. -/
theorem signed_superset_sieve {labels : List C} (nodup : labels.Nodup) (hit : C → Prop) :
    SupersetSieve labels hit = @ite Int (AllHit labels hit) (Classical.propDecidable _) 1 0 := by
  classical
  induction labels with
  | nil => simp [SupersetSieve, predicateCandidates, HitAllowed, selectionSize, AllHit, alternating_sign_zero]
  | cons c labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    have bound := fun selected : C → Prop => selection_size_bound labels selected
    have insertWeight : (fun selected : C → Prop =>
        if HitAllowed (c :: labels) hit (fun v => v = c ∨ selected v) then
          AlternatingSign ((c :: labels).length - selectionSize (c :: labels) (fun v => v = c ∨ selected v)) else 0) =
        (fun selected => if HitAllowed labels hit selected then
          AlternatingSign (labels.length - selectionSize labels selected) else 0) := by
      funext selected
      rw [propext (hit_allowed_insert fresh hit selected), selection_size_insert fresh]
      simp only [List.length_cons, Nat.add_sub_add_right]
    have eraseWeight : (fun selected : C → Prop =>
        if HitAllowed (c :: labels) hit (fun v => v ≠ c ∧ selected v) then
          AlternatingSign ((c :: labels).length - selectionSize (c :: labels) (fun v => v ≠ c ∧ selected v)) else 0) =
        (fun selected => if ¬ hit c ∧ HitAllowed labels hit selected then
          -AlternatingSign (labels.length - selectionSize labels selected) else 0) := by
      funext selected
      rw [propext (hit_allowed_erase fresh hit selected), selection_size_erase fresh]
      have difference : (c :: labels).length - selectionSize labels selected =
          (labels.length - selectionSize labels selected) + 1 := by
        have bounded := bound selected
        simp only [List.length_cons]
        omega
      rw [difference, alternating_sign_succ]
      by_cases allowed : ¬ hit c ∧ HitAllowed labels hit selected
      · rw [if_pos allowed, if_pos allowed]
      · rw [if_neg allowed, if_neg allowed]
    unfold SupersetSieve
    rw [predicateCandidates, List.map_append, List.sum_append, List.map_map, List.map_map]
    simp only [Function.comp_def]
    rw [insertWeight, eraseWeight]
    by_cases used : hit c
    · have noErase : (fun selected : C → Prop =>
          if ¬ hit c ∧ HitAllowed labels hit selected then -AlternatingSign
            (labels.length - selectionSize labels selected) else 0) = fun _ => 0 := by
        funext selected
        simp [used]
      rw [noErase, sum_map_zero_integer, Int.add_zero]
      have result := ih tail
      simpa only [SupersetSieve, all_hit_cons, used, true_and] using result
    · have cancellation : (fun selected : C → Prop =>
          if ¬ hit c ∧ HitAllowed labels hit selected then -AlternatingSign
            (labels.length - selectionSize labels selected) else 0) =
          (fun selected => -(if HitAllowed labels hit selected then
            AlternatingSign (labels.length - selectionSize labels selected) else 0)) := by
        funext selected
        by_cases allowed : HitAllowed labels hit selected <;> simp [used, allowed]
      rw [cancellation, sum_map_neg_integer]
      have cancel : ∀ n : Int, n + -n = 0 := by intro n; omega
      rw [cancel]
      simp only [all_hit_cons, used, false_and, if_false]

noncomputable def fullHitListing (population : FiniteListing A) (events : FiniteListing C)
    (hit : A → C → Prop) : FiniteListing {a // AllHit events.elements (hit a)} :=
  subtypeListing population _

noncomputable def allowedHitListing (population : FiniteListing A) (events : FiniteListing C)
    (hit : A → C → Prop) (selected : C → Prop) :
    FiniteListing {a // HitAllowed events.elements (hit a) selected} := subtypeListing population _

theorem signed_allowed_subset_count (population : FiniteListing A) (events : FiniteListing C)
    (hit : A → C → Prop) :
    (finiteCardinality ⟨fullHitListing population events hit⟩ : Int) =
      ((predicateCandidates events.elements).map (fun selected =>
        AlternatingSign (events.elements.length - selectionSize events.elements selected) *
          (finiteCardinality ⟨allowedHitListing population events hit selected⟩ : Int))).sum := by
  classical
  have counts : ∀ selected, (finiteCardinality ⟨allowedHitListing population events hit selected⟩ : Int) =
      (population.elements.map (fun a => if HitAllowed events.elements (hit a) selected then (1 : Int) else 0)).sum := by
    intro selected
    rw [cardinality_from_listing _ (allowedHitListing population events hit selected)]
    change ((subtypeListing population (fun a => HitAllowed events.elements (hit a) selected)).elements.length : Int) = _
    rw [subtypeListing_length]
    exact (sum_map_predicate_integer _ _).symm
  have weights : ∀ selected, AlternatingSign (events.elements.length - selectionSize events.elements selected) *
        (finiteCardinality ⟨allowedHitListing population events hit selected⟩ : Int) =
      (population.elements.map (fun a => if HitAllowed events.elements (hit a) selected then
        AlternatingSign (events.elements.length - selectionSize events.elements selected) else 0)).sum := by
    intro selected
    rw [counts, ← sum_map_mul_left_integer]
    exact congrArg List.sum (List.map_congr_left (fun a _ => by
      by_cases allowed : HitAllowed events.elements (hit a) selected <;> simp [allowed]))
  rw [show ((predicateCandidates events.elements).map (fun selected =>
      AlternatingSign (events.elements.length - selectionSize events.elements selected) *
        (finiteCardinality ⟨allowedHitListing population events hit selected⟩ : Int))).sum =
      ((predicateCandidates events.elements).map (fun selected =>
        (population.elements.map (fun a => if HitAllowed events.elements (hit a) selected then
          AlternatingSign (events.elements.length - selectionSize events.elements selected) else 0)).sum)).sum
      from congrArg List.sum (List.map_congr_left (fun selected _ => weights selected))]
  rw [sum_map_exchange_integer]
  have evaluated : (population.elements.map (fun a =>
      ((predicateCandidates events.elements).map (fun selected => if HitAllowed events.elements (hit a) selected then
        AlternatingSign (events.elements.length - selectionSize events.elements selected) else 0)).sum)).sum =
      (population.elements.map (fun a => if AllHit events.elements (hit a) then (1 : Int) else 0)).sum :=
    congrArg List.sum (List.map_congr_left (fun a _ => signed_superset_sieve events.nodup (hit a)))
  rw [evaluated, sum_map_predicate_integer, cardinality_from_listing _ (fullHitListing population events hit)]
  unfold fullHitListing
  rw [subtypeListing_length]

end ReducibleFlow.Formal

