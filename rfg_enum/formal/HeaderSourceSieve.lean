module
public import HeaderSourceLayerCounting
public import WeightedSelectionSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w
variable {G : Type u} {I : Type v} {V : Type w}

theorem source_population_weighted_sieve (population : FiniteListing G) (headers : FiniteListing I)
    (relation : G → I → I → Prop) (acyclic : ∀ graph, Acyclic (relation graph))
    (nonempty : Nonempty I) (weight : G → Int) :
    (population.elements.map weight).sum =
      ((predicateCandidates headers.elements).map (fun selected =>
        (if selectionSize headers.elements selected = 0 then 0 else
          AlternatingSign (selectionSize headers.elements selected + 1)) *
        (((selectedEventListing population headers
          (fun graph header => Source (relation graph) header) selected).elements.map
          (fun graph => weight graph.val)).sum))).sum := by
  classical
  have hasHit : ∀ graph, SomeHit headers.elements (fun header => Source (relation graph) header) := by
    intro graph
    obtain ⟨source, isSource⟩ := finite_acyclic_has_source headers (acyclic graph) nonempty
    exact ⟨source, headers.complete source, isSource⟩
  have sieve := weighted_selected_event_union population headers
    (fun graph header => Source (relation graph) header) weight
  rw [weighted_subtype_sum_integer] at sieve
  have allWeights : population.elements.map (fun graph =>
      if SomeHit headers.elements (fun header => Source (relation graph) header)
      then weight graph else 0) = population.elements.map weight :=
    List.map_congr_left (fun graph _ => if_pos (hasHit graph))
  rw [allWeights] at sieve
  exact sieve

theorem finite_listing_ones_integer (population : FiniteListing G) :
    (population.elements.map (fun _ => (1 : Int))).sum = (finiteCardinality ⟨population⟩ : Int) := by
  have cast := sum_map_nat_cast population.elements (fun _ => 1)
  simp only [Int.natCast_one] at cast
  rw [sum_map_constant, Nat.mul_one] at cast
  exact cast.trans (congrArg (fun n : Nat => (n : Int)) (cardinality_from_listing _ population).symm)

theorem source_population_count_sieve (population : FiniteListing G) (headers : FiniteListing I)
    (relation : G → I → I → Prop) (acyclic : ∀ graph, Acyclic (relation graph))
    (nonempty : Nonempty I) :
    (finiteCardinality ⟨population⟩ : Int) =
      ((predicateCandidates headers.elements).map (fun selected =>
        (if selectionSize headers.elements selected = 0 then 0 else
          AlternatingSign (selectionSize headers.elements selected + 1)) *
        (finiteCardinality ⟨selectedEventListing population headers
          (fun graph header => Source (relation graph) header) selected⟩ : Int))).sum := by
  have sieve := source_population_weighted_sieve population headers relation acyclic nonempty (fun _ => 1)
  rw [finite_listing_ones_integer] at sieve
  refine sieve.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [finite_listing_ones_integer]

theorem acyclic_header_source_sieve (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (nonempty : Nonempty I) :
    (finiteCardinality ⟨acyclicHeaderGraphListing tails heads owner⟩ : Int) =
      ((predicateCandidates heads.elements).map (fun selected =>
        (if selectionSize heads.elements selected = 0 then 0 else
          AlternatingSign (selectionSize heads.elements selected + 1)) *
        (finiteCardinality ⟨selectedEventListing (acyclicHeaderGraphListing tails heads owner) heads
          (fun graph head => Source (headerCondensation owner graph.val) head) selected⟩ : Int))).sum :=
  source_population_count_sieve (acyclicHeaderGraphListing tails heads owner) heads
    (fun graph => headerCondensation owner graph.val) (fun graph => graph.property.2) nonempty

end ReducibleFlow.Formal

