module
public import EquivariantHeaderSourceLayers
public import HeaderSourceSieve
public import DAGOrbitTransfer

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w
variable {V : Type u} {I : Type v} {G : Type w}

def permutationInvariantGraphIso (permutation : LabelIso V V) (E : V → V → Prop)
    (invariant : PermutationInvariant permutation E) : GraphIso E E where
  forward := permutation.forward
  backward := permutation.backward
  left_inverse := permutation.left_inverse
  right_inverse := permutation.right_inverse
  edge_iff := invariant

theorem source_permutation_invariant {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (v : V) :
    Source E v ↔ Source E (permutation.forward v) := by
  constructor
  · intro source a edge
    have oldEdge := (invariant (permutation.backward a) v).mpr
      (by simpa only [permutation.right_inverse] using edge)
    exact source (permutation.backward a) oldEdge
  · intro source a edge
    exact source (permutation.forward a) ((invariant a v).mp edge)

theorem permutation_orbit_source_iff {permutation : LabelIso V V} {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (v : V) :
    Source (PermutationOrbitRelation E permutation) (permutationOrbitOf permutation v) ↔ Source E v := by
  constructor
  · intro source a edge
    exact source (permutationOrbitOf permutation a) ⟨a, v, rfl, rfl, edge⟩
  · intro source orbit edge
    obtain ⟨a, b, _, same, ab⟩ := edge
    let predicate : InvariantPredicate permutation :=
      ⟨Source E, source_permutation_invariant invariant⟩
    have sourceB := (invariant_predicate_constant_on_orbit predicate
      (permutation_orbit_eq_iff.mp same)).mpr source
    exact sourceB a ab

theorem source_orbit_selection_iff (vertices : FiniteListing V) (permutation : LabelIso V V)
    {E : V → V → Prop} (invariant : PermutationInvariant permutation E)
    (selected : PermutationOrbit permutation → Prop) :
    SelectionHit (quotientListing vertices (permutationOrbitSetoid permutation)).elements
      (Source (PermutationOrbitRelation E permutation)) selected ↔
        ∀ v, selected (permutationOrbitOf permutation v) → Source E v := by
  constructor
  · intro hit v chosen
    exact (permutation_orbit_source_iff invariant v).mp
      (hit _ ((quotientListing vertices (permutationOrbitSetoid permutation)).complete _) chosen)
  · intro hit orbit _ chosen
    induction orbit using Quotient.inductionOn with
    | h v => exact (permutation_orbit_source_iff invariant v).mpr (hit v chosen)

theorem equivariant_source_population_count_sieve (population : FiniteListing G) (vertices : FiniteListing V)
    (permutation : LabelIso V V) (relation : G → V → V → Prop)
    (invariant : ∀ graph, PermutationInvariant permutation (relation graph))
    (acyclic : ∀ graph, Acyclic (relation graph)) (nonempty : Nonempty V) :
    (finiteCardinality ⟨population⟩ : Int) =
      ((predicateCandidates (quotientListing vertices (permutationOrbitSetoid permutation)).elements).map
        (fun selected =>
          (if selectionSize (quotientListing vertices (permutationOrbitSetoid permutation)).elements selected = 0
            then 0 else AlternatingSign
              (selectionSize (quotientListing vertices (permutationOrbitSetoid permutation)).elements selected + 1)) *
          (finiteCardinality ⟨selectedEventListing population
            (quotientListing vertices (permutationOrbitSetoid permutation))
            (fun graph orbit => Source (PermutationOrbitRelation (relation graph) permutation) orbit) selected⟩ : Int))).sum := by
  have quotientNonempty : Nonempty (PermutationOrbit permutation) :=
    nonempty.elim (fun v => ⟨permutationOrbitOf permutation v⟩)
  exact source_population_count_sieve population
    (quotientListing vertices (permutationOrbitSetoid permutation))
    (fun graph => PermutationOrbitRelation (relation graph) permutation)
    (fun graph => acyclic_implies_orbit_acyclic vertices (acyclic graph)
      (permutationInvariantGraphIso permutation (relation graph) (invariant graph))) quotientNonempty

theorem header_condensation_permutation_invariant (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    {edges : V → I → Prop}
    (invariant : ∀ v i, edges v i ↔ edges (tailPermutation.forward v) (headPermutation.forward i)) :
    PermutationInvariant headPermutation (headerCondensation owner edges) := by
  intro i j
  constructor
  · rintro ⟨v, owned, edge⟩
    exact ⟨tailPermutation.forward v, (commutes v).trans (congrArg headPermutation.forward owned),
      (invariant v j).mp edge⟩
  · rintro ⟨v, owned, edge⟩
    have ownedBack : owner (tailPermutation.backward v) = i := by
      apply label_iso_injective headPermutation
      exact (commutes (tailPermutation.backward v)).symm.trans
        ((congrArg owner (tailPermutation.right_inverse v)).trans owned)
    exact ⟨tailPermutation.backward v, ownedBack,
      (invariant (tailPermutation.backward v) j).mpr
        (by simpa only [tailPermutation.right_inverse] using edge)⟩

theorem equivariant_header_condensation_source_sieve (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (nonempty : Nonempty I) :
    (finiteCardinality ⟨equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation⟩ : Int) =
      ((predicateCandidates (quotientListing heads (permutationOrbitSetoid headPermutation)).elements).map
        (fun selected =>
          (if selectionSize (quotientListing heads (permutationOrbitSetoid headPermutation)).elements selected = 0
            then 0 else AlternatingSign
              (selectionSize (quotientListing heads (permutationOrbitSetoid headPermutation)).elements selected + 1)) *
          (finiteCardinality ⟨selectedEventListing
            (equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation)
            (quotientListing heads (permutationOrbitSetoid headPermutation))
            (fun graph orbit => Source
              (PermutationOrbitRelation (headerCondensation owner graph.val.val) headPermutation) orbit) selected⟩ : Int))).sum :=
  equivariant_source_population_count_sieve
    (equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation) heads headPermutation
    (fun graph => headerCondensation owner graph.val.val)
    (fun graph => header_condensation_permutation_invariant owner tailPermutation headPermutation commutes graph.property)
    (fun graph => graph.val.property.2) nonempty

end ReducibleFlow.Formal

