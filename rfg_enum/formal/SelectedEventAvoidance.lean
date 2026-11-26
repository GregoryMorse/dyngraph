module
public import WeightedSelectionSieve
public import FixedMarkedSinkCounting
public import FlatStrongCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {C : Type w}

theorem weighted_selected_event_avoidance (population : FiniteListing A) (events : FiniteListing C)
    (hit : A → C → Prop) (weight : A → Int) :
    ((subtypeListing population (fun a => ¬ SomeHit events.elements (hit a))).elements.map
      (fun a => weight a.val)).sum =
      ((predicateCandidates events.elements).map (fun selected =>
        AlternatingSign (selectionSize events.elements selected) *
          (((selectedEventListing population events hit selected).elements.map
            (fun a => weight a.val)).sum))).sum := by
  classical
  have intersections : ∀ selected,
      AlternatingSign (selectionSize events.elements selected) *
        (((selectedEventListing population events hit selected).elements.map (fun a => weight a.val)).sum) =
      (population.elements.map (fun a =>
        (if SelectionHit events.elements (hit a) selected then
          AlternatingSign (selectionSize events.elements selected) else 0) * weight a)).sum := by
    intro selected
    rw [selectedEventListing, weighted_subtype_sum_integer, ← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    by_cases allowed : SelectionHit events.elements (hit a) selected <;> simp [allowed]
  rw [show ((predicateCandidates events.elements).map (fun selected =>
      AlternatingSign (selectionSize events.elements selected) *
        (((selectedEventListing population events hit selected).elements.map (fun a => weight a.val)).sum))).sum =
      ((predicateCandidates events.elements).map (fun selected =>
        (population.elements.map (fun a =>
          (if SelectionHit events.elements (hit a) selected then
            AlternatingSign (selectionSize events.elements selected) else 0) * weight a)).sum)).sum
      from congrArg List.sum (List.map_congr_left (fun selected _ => intersections selected))]
  rw [sum_map_exchange_integer]
  have evaluated : (population.elements.map (fun a =>
      ((predicateCandidates events.elements).map (fun selected =>
        (if SelectionHit events.elements (hit a) selected then
          AlternatingSign (selectionSize events.elements selected) else 0) * weight a)).sum)).sum =
      (population.elements.map (fun a => if ¬ SomeHit events.elements (hit a) then weight a else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [sum_map_mul_right_integer]
    change ContainedSieve events.elements (hit a) * weight a = _
    rw [signed_contained_sieve events.nodup]
    by_cases existsHit : SomeHit events.elements (hit a) <;> simp [existsHit]
  rw [evaluated, weighted_subtype_sum_integer]

theorem selected_event_avoidance_count (population : FiniteListing A) (events : FiniteListing C)
    (hit : A → C → Prop) :
    (finiteCardinality ⟨subtypeListing population (fun a => ¬ SomeHit events.elements (hit a))⟩ : Int) =
      ((predicateCandidates events.elements).map (fun selected =>
        AlternatingSign (selectionSize events.elements selected) *
          (finiteCardinality ⟨selectedEventListing population events hit selected⟩ : Int))).sum := by
  have sieve := weighted_selected_event_avoidance population events hit (fun _ => 1)
  rw [finite_listing_ones_integer] at sieve
  exact sieve.trans (congrArg List.sum (List.map_congr_left
    (fun selected _ => congrArg (fun count => AlternatingSign (selectionSize events.elements selected) * count)
      (finite_listing_ones_integer (selectedEventListing population events hit selected)))))

noncomputable def avoidingPredicateListing (vertices : FiniteListing A) (forbidden : A → Prop) :
    FiniteListing {bits : A → Prop // ∀ v, forbidden v → ¬ bits v} :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _

def avoidingPredicateToCover {forbidden : A → Prop}
    (bits : {bits : A → Prop // ∀ v, forbidden v → ¬ bits v}) : CoverPredicate forbidden :=
  ⟨fun v => ¬ bits.val v, bits.property⟩

def coverToAvoidingPredicate {forbidden : A → Prop} (bits : CoverPredicate forbidden) :
    {bits : A → Prop // ∀ v, forbidden v → ¬ bits v} :=
  ⟨fun v => ¬ bits.val v, fun v forbidden => fun neg => neg (bits.property v forbidden)⟩

theorem avoiding_predicate_count (vertices : FiniteListing A) (forbidden : A → Prop) :
    finiteCardinality ⟨avoidingPredicateListing vertices forbidden⟩ =
      2 ^ (vertices.elements.length - selectionSize vertices.elements forbidden) := by
  classical
  rw [cardinality_bijection _ ⟨coverPredicateListing vertices forbidden⟩
    avoidingPredicateToCover coverToAvoidingPredicate
    (fun bits => Subtype.ext (funext (fun v => propext (Classical.not_not))))
    (fun bits => Subtype.ext (funext (fun v => propext (Classical.not_not))))]
  exact cover_predicate_count vertices forbidden

end ReducibleFlow.Formal

