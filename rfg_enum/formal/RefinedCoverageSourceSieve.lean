module
public import ForestLeafSieve
public import CoverageLift
public import WeightedIntegerPiSums
public import MarkedDAGOptionStatistics

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {R : Type u} {T : Type w} {F : Type w} {M : Type q}

open Classical

noncomputable def bipartiteOutDegree (targets : FiniteListing T) (edges : R → T → Prop) (r : R) : Nat :=
  selectionSize targets.elements (edges r)

noncomputable def bipartiteDegreeWeight (rows : FiniteListing R) (targets : FiniteListing T)
    (edges : R → T → Prop) (weights : R → Int) : Int :=
  (rows.elements.map (fun r => weights r ^ bipartiteOutDegree targets edges r)).prod

noncomputable def BipartiteCoverageDegreeCount (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) (degree : R → Nat) : Nat :=
  finiteCardinality ⟨subtypeListing
    (fullHitListing (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget) rows RowHit)
    (fun graph => ∀ r, bipartiteOutDegree (sumListing free mandatory) graph.val.val r = degree r)⟩

theorem bipartite_coverage_degree_indicator_count (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) (degree : R → Nat) :
    ((fullHitListing (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget) rows RowHit).elements.map
      (fun graph => if ∀ r, bipartiteOutDegree (sumListing free mandatory) graph.val.val r = degree r
        then (1 : Int) else 0)).sum = (BipartiteCoverageDegreeCount rows free mandatory degree : Int) :=
  finite_listing_indicator_count_integer _ _

theorem bipartite_coverage_degree_source_sieve (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) (degree : R → Nat) :
    (BipartiteCoverageDegreeCount rows free mandatory degree : Int) =
      ((predicateCandidates rows.elements).map (fun selected =>
        AlternatingSign (rows.elements.length - selectionSize rows.elements selected) *
          ((allowedHitListing (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget)
            rows RowHit selected).elements.map (fun graph =>
              if ∀ r, bipartiteOutDegree (sumListing free mandatory) graph.val.val r = degree r
              then (1 : Int) else 0)).sum)).sum := by
  rw [← bipartite_coverage_degree_indicator_count]
  exact weighted_allowed_subset_sieve _ rows RowHit (fun graph =>
    if ∀ r, bipartiteOutDegree (sumListing free mandatory) graph.val r = degree r then (1 : Int) else 0)

theorem bipartite_coverage_weighted_source_sieve (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) (weights : R → Int) :
    ((fullHitListing (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget) rows RowHit).elements.map
      (fun graph => bipartiteDegreeWeight rows (sumListing free mandatory) graph.val.val weights)).sum =
      ((predicateCandidates rows.elements).map (fun selected =>
        AlternatingSign (rows.elements.length - selectionSize rows.elements selected) *
          ((allowedHitListing (requiredColumnsListing rows (sumListing free mandatory) MandatoryTarget)
            rows RowHit selected).elements.map (fun graph =>
              bipartiteDegreeWeight rows (sumListing free mandatory) graph.val.val weights)).sum)).sum :=
  weighted_allowed_subset_sieve _ rows RowHit (fun graph =>
    bipartiteDegreeWeight rows (sumListing free mandatory) graph.val weights)

theorem bipartite_out_degree_disjoint_targets (first : FiniteListing F) (second : FiniteListing M)
    (edges : R → Sum F M → Prop) (r : R) :
    bipartiteOutDegree (sumListing first second) edges r =
      bipartiteOutDegree first (fun s t => edges s (.inl t)) r +
        bipartiteOutDegree second (fun s t => edges s (.inr t)) r := by
  have flags : edges r = Sum.elim (fun t => edges r (.inl t)) (fun t => edges r (.inr t)) := by
    funext t
    cases t <;> rfl
  unfold bipartiteOutDegree
  rw [flags, selection_size_marked_sum]

theorem bipartite_degree_weight_disjoint_targets (rows : FiniteListing R)
    (first : FiniteListing F) (second : FiniteListing M)
    (edges : R → Sum F M → Prop) (weights : R → Int) :
    bipartiteDegreeWeight rows (sumListing first second) edges weights =
      bipartiteDegreeWeight rows first (fun s t => edges s (.inl t)) weights *
        bipartiteDegreeWeight rows second (fun s t => edges s (.inr t)) weights := by
  unfold bipartiteDegreeWeight
  have factors : (fun r => weights r ^ bipartiteOutDegree (sumListing first second) edges r) =
      (fun r => weights r ^ bipartiteOutDegree first (fun s t => edges s (.inl t)) r *
        weights r ^ bipartiteOutDegree second (fun s t => edges s (.inr t)) r) := by
    funext r
    rw [bipartite_out_degree_disjoint_targets, Int.pow_add]
  rw [factors, product_map_mul_integer]

theorem bipartite_coverage_degree_above_bound (rows : FiniteListing R) (free : FiniteListing F)
    (mandatory : FiniteListing M) (degree : R → Nat) (r : R)
    (large : (sumListing free mandatory).elements.length < degree r) :
    BipartiteCoverageDegreeCount rows free mandatory degree = 0 := by
  apply cardinality_empty
  intro graph
  have bound := selection_size_bound (sumListing free mandatory).elements (graph.val.val.val r)
  have key := graph.property r
  unfold bipartiteOutDegree at key
  omega

end ReducibleFlow.Formal

