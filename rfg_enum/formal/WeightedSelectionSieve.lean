module
public import SignedSubsetSieves
public import WeightedRelabeling

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {C : Type w}

def SelectionHit (labels : List C) (hit selected : C → Prop) : Prop :=
  ∀ c, c ∈ labels → selected c → hit c

def SomeHit (labels : List C) (hit : C → Prop) : Prop :=
  ∃ c, c ∈ labels ∧ hit c

noncomputable def ContainedSieve (labels : List C) (hit : C → Prop) : Int := by
  classical
  exact ((predicateCandidates labels).map (fun selected =>
    if SelectionHit labels hit selected then AlternatingSign (selectionSize labels selected) else 0)).sum

noncomputable def NonemptyContainedSieve (labels : List C) (hit : C → Prop) : Int := by
  classical
  exact ((predicateCandidates labels).map (fun selected =>
    if SelectionHit labels hit selected ∧ selectionSize labels selected ≠ 0 then
      AlternatingSign (selectionSize labels selected + 1) else 0)).sum

theorem selection_hit_insert {c : C} {labels : List C} (fresh : c ∉ labels)
    (hit selected : C → Prop) :
    SelectionHit (c :: labels) hit (fun v => v = c ∨ selected v) ↔
      hit c ∧ SelectionHit labels hit selected := by
  constructor
  · intro allowed
    exact ⟨allowed c List.mem_cons_self (Or.inl rfl),
      fun v member chosen => allowed v (List.mem_cons.mpr (Or.inr member)) (Or.inr chosen)⟩
  · intro ⟨first, allowed⟩ v member chosen
    rcases List.mem_cons.mp member with same | tail
    · exact same ▸ first
    · rcases chosen with same | selected
      · exact False.elim (fresh (same ▸ tail))
      · exact allowed v tail selected

theorem selection_hit_erase {c : C} {labels : List C} (fresh : c ∉ labels)
    (hit selected : C → Prop) :
    SelectionHit (c :: labels) hit (fun v => v ≠ c ∧ selected v) ↔
      SelectionHit labels hit selected := by
  constructor
  · intro allowed v member chosen
    exact allowed v (List.mem_cons.mpr (Or.inr member))
      ⟨fun same => fresh (same ▸ member), chosen⟩
  · intro allowed v member chosen
    rcases List.mem_cons.mp member with same | tail
    · exact False.elim (chosen.1 same)
    · exact allowed v tail chosen.2

theorem some_hit_cons (c : C) (labels : List C) (hit : C → Prop) :
    SomeHit (c :: labels) hit ↔ hit c ∨ SomeHit labels hit := by
  constructor
  · intro ⟨v, member, used⟩
    rcases List.mem_cons.mp member with same | tail
    · exact Or.inl (same ▸ used)
    · exact Or.inr ⟨v, tail, used⟩
  · intro existsHit
    rcases existsHit with first | ⟨v, member, used⟩
    · exact ⟨c, List.mem_cons_self, first⟩
    · exact ⟨v, List.mem_cons.mpr (Or.inr member), used⟩

/-- Inclusion-exclusion on the actual complete Boolean subset listing.
No event-independence premise is needed. -/
theorem signed_contained_sieve {labels : List C} (nodup : labels.Nodup) (hit : C → Prop) :
    ContainedSieve labels hit = @ite Int (SomeHit labels hit) (Classical.propDecidable _) 0 1 := by
  classical
  induction labels with
  | nil => simp [ContainedSieve, predicateCandidates, SelectionHit, selectionSize, SomeHit,
      alternating_sign_zero]
  | cons c labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    have insertWeight : (fun selected : C → Prop =>
        if SelectionHit (c :: labels) hit (fun v => v = c ∨ selected v) then
          AlternatingSign (selectionSize (c :: labels) (fun v => v = c ∨ selected v)) else 0) =
        (fun selected => if hit c ∧ SelectionHit labels hit selected then
          -AlternatingSign (selectionSize labels selected) else 0) := by
      funext selected
      rw [propext (selection_hit_insert fresh hit selected), selection_size_insert fresh,
        alternating_sign_succ]
      by_cases allowed : hit c ∧ SelectionHit labels hit selected
      · rw [if_pos allowed, if_pos allowed]
      · rw [if_neg allowed, if_neg allowed]
    have eraseWeight : (fun selected : C → Prop =>
        if SelectionHit (c :: labels) hit (fun v => v ≠ c ∧ selected v) then
          AlternatingSign (selectionSize (c :: labels) (fun v => v ≠ c ∧ selected v)) else 0) =
        (fun selected => if SelectionHit labels hit selected then
          AlternatingSign (selectionSize labels selected) else 0) := by
      funext selected
      rw [propext (selection_hit_erase fresh hit selected), selection_size_erase fresh]
    unfold ContainedSieve
    rw [predicateCandidates, List.map_append, List.sum_append, List.map_map, List.map_map]
    simp only [Function.comp_def]
    rw [insertWeight, eraseWeight]
    by_cases used : hit c
    · have cancellation : (fun selected : C → Prop =>
          if hit c ∧ SelectionHit labels hit selected then
            -AlternatingSign (selectionSize labels selected) else 0) =
          (fun selected => -(if SelectionHit labels hit selected then
            AlternatingSign (selectionSize labels selected) else 0)) := by
        funext selected
        by_cases allowed : SelectionHit labels hit selected <;> simp [used, allowed]
      rw [cancellation, sum_map_neg_integer]
      have cancel : ∀ n : Int, -n + n = 0 := by intro n; omega
      rw [cancel]
      simp only [some_hit_cons, used, true_or, if_true]
    · have noInsert : (fun selected : C → Prop =>
          if hit c ∧ SelectionHit labels hit selected then
            -AlternatingSign (selectionSize labels selected) else 0) = fun _ => 0 := by
        funext selected
        simp [used]
      rw [noInsert, sum_map_zero_integer, Int.zero_add]
      simpa only [ContainedSieve, some_hit_cons, used, false_or] using ih tail

theorem selection_size_zero_no_member {labels : List C} {selected : C → Prop}
    (zero : selectionSize labels selected = 0) {c : C} (member : c ∈ labels) : ¬ selected c := by
  classical
  intro chosen
  have empty : labels.filter (fun v => decide (selected v)) = [] :=
    List.length_eq_zero_iff.mp zero
  have inFilter : c ∈ labels.filter (fun v => decide (selected v)) :=
    List.mem_filter.mpr ⟨member, decide_eq_true chosen⟩
  rw [empty] at inFilter
  cases inFilter

theorem signed_nonempty_contained_sieve {labels : List C} (nodup : labels.Nodup) (hit : C → Prop) :
    NonemptyContainedSieve labels hit = @ite Int (SomeHit labels hit) (Classical.propDecidable _) 1 0 := by
  classical
  have pointwise : ∀ selected : C → Prop,
      (if SelectionHit labels hit selected then AlternatingSign (selectionSize labels selected) else 0) +
        (if SelectionHit labels hit selected ∧ selectionSize labels selected ≠ 0 then
          AlternatingSign (selectionSize labels selected + 1) else 0) =
        if selectionSize labels selected = 0 then 1 else 0 := by
    intro selected
    by_cases zero : selectionSize labels selected = 0
    · have allowed : SelectionHit labels hit selected :=
        fun c member chosen => False.elim (selection_size_zero_no_member zero member chosen)
      simp [zero, allowed, alternating_sign_zero]
    · by_cases allowed : SelectionHit labels hit selected
      · rw [if_pos allowed, if_pos ⟨allowed, zero⟩, if_neg zero, alternating_sign_succ]
        omega
      · simp [allowed, zero]
  have emptyCount : ((predicateCandidates labels).map (fun selected =>
      if selectionSize labels selected = 0 then (1 : Int) else 0)).sum = 1 := by
    rw [sum_map_predicate_integer, predicate_candidates_size_count nodup,
      binomial_zero_column, Int.natCast_one]
  have total : ContainedSieve labels hit + NonemptyContainedSieve labels hit = 1 := by
    unfold ContainedSieve NonemptyContainedSieve
    rw [← sum_map_add_integer]
    exact (congrArg List.sum (List.map_congr_left (fun selected _ => pointwise selected))).trans emptyCount
  have sieve := signed_contained_sieve nodup hit
  by_cases existsHit : SomeHit labels hit
  · rw [if_pos existsHit] at sieve ⊢
    omega
  · rw [if_neg existsHit] at sieve ⊢
    omega

theorem filtered_weighted_sum_integer (labels : List A) (P : A → Prop)
    [DecidablePred P] (weight : A → Int) :
    ((labels.filter (fun a => decide (P a))).map weight).sum =
      (labels.map (fun a => if P a then weight a else 0)).sum := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    by_cases selected : P a <;> simp [selected, ih]

theorem weighted_subtype_sum_integer (listing : FiniteListing A) (P : A → Prop)
    [DecidablePred P] (weight : A → Int) :
    ((subtypeListing listing P).elements.map (fun a => weight a.val)).sum =
      (listing.elements.map (fun a => if P a then weight a else 0)).sum := by
  classical
  change ((uniqueList (subtypeVertices P listing.elements)).map (fun a => weight a.val)).sum = _
  rw [uniqueList_eq_of_nodup (subtypeVertices_nodup P listing.nodup)]
  have mapped := congrArg (fun labels => (labels.map weight).sum) (subtypeVertices_values P listing.elements)
  rw [List.map_map] at mapped
  exact mapped.trans (filtered_weighted_sum_integer listing.elements P weight)

theorem permutation_sum_integer {first second : List Int} (perm : first.Perm second) :
    first.sum = second.sum := by
  induction perm with
  | nil => rfl
  | cons a _ ih => simp only [List.sum_cons, ih]
  | swap a b tail => simp only [List.sum_cons]; omega
  | trans _ _ first second => exact first.trans second

theorem weighted_sum_relabel_integer (source : FiniteListing A) (target : FiniteListing C)
    (iso : LabelIso A C) (first : A → Int) (second : C → Int)
    (weights : ∀ a, first a = second (iso.forward a)) :
    (source.elements.map first).sum = (target.elements.map second).sum := by
  have sums := permutation_sum_integer ((label_iso_listing_permutation source target iso).map second)
  rw [List.map_map] at sums
  exact (congrArg List.sum (List.map_congr_left (fun a _ => weights a))).trans sums

noncomputable def selectedEventListing (population : FiniteListing A) (events : FiniteListing C)
    (hit : A → C → Prop) (selected : C → Prop) :
    FiniteListing {a // SelectionHit events.elements (hit a) selected} := subtypeListing population _

/-- Exact weighted union identity. The selected intersections are real
subtype families, rather than formal coefficients postulated by the sieve. -/
theorem weighted_selected_event_union (population : FiniteListing A) (events : FiniteListing C)
    (hit : A → C → Prop) (weight : A → Int) :
    ((subtypeListing population (fun a => SomeHit events.elements (hit a))).elements.map
      (fun a => weight a.val)).sum =
      ((predicateCandidates events.elements).map (fun selected =>
        (if selectionSize events.elements selected = 0 then 0 else
          AlternatingSign (selectionSize events.elements selected + 1)) *
        (((selectedEventListing population events hit selected).elements.map
          (fun a => weight a.val)).sum))).sum := by
  classical
  have intersections : ∀ selected,
      (if selectionSize events.elements selected = 0 then 0 else
        AlternatingSign (selectionSize events.elements selected + 1)) *
      (((selectedEventListing population events hit selected).elements.map
        (fun a => weight a.val)).sum) =
      (population.elements.map (fun a =>
        (if SelectionHit events.elements (hit a) selected ∧ selectionSize events.elements selected ≠ 0 then
          AlternatingSign (selectionSize events.elements selected + 1) else 0) * weight a)).sum := by
    intro selected
    rw [selectedEventListing, weighted_subtype_sum_integer, ← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    by_cases zero : selectionSize events.elements selected = 0 <;>
      by_cases allowed : SelectionHit events.elements (hit a) selected <;> simp [zero, allowed]
  rw [show ((predicateCandidates events.elements).map (fun selected =>
        (if selectionSize events.elements selected = 0 then 0 else
          AlternatingSign (selectionSize events.elements selected + 1)) *
        (((selectedEventListing population events hit selected).elements.map
          (fun a => weight a.val)).sum))).sum =
      ((predicateCandidates events.elements).map (fun selected =>
        (population.elements.map (fun a =>
          (if SelectionHit events.elements (hit a) selected ∧ selectionSize events.elements selected ≠ 0 then
            AlternatingSign (selectionSize events.elements selected + 1) else 0) * weight a)).sum)).sum
      from congrArg List.sum (List.map_congr_left (fun selected _ => intersections selected))]
  rw [sum_map_exchange_integer]
  have evaluated : (population.elements.map (fun a =>
      ((predicateCandidates events.elements).map (fun selected =>
        (if SelectionHit events.elements (hit a) selected ∧ selectionSize events.elements selected ≠ 0 then
          AlternatingSign (selectionSize events.elements selected + 1) else 0) * weight a)).sum)).sum =
      (population.elements.map (fun a => if SomeHit events.elements (hit a) then weight a else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [sum_map_mul_right_integer]
    change NonemptyContainedSieve events.elements (hit a) * weight a = _
    rw [signed_nonempty_contained_sieve events.nodup]
    by_cases existsHit : SomeHit events.elements (hit a) <;> simp [existsHit]
  rw [evaluated, weighted_subtype_sum_integer]

end ReducibleFlow.Formal

