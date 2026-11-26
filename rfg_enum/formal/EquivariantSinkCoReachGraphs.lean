module
public import EquivariantPoolReachability
public import SinkCoReachGraphs
public import InvariantPredicateOrbits

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {I : Type v} {P : Type p}

abbrev EquivariantReachableSinkPoolHeaderGraph (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  EquivariantReachablePoolHeaderGraph owner tailPermutation headPermutation poolPermutation ×
    InvariantPredicate tailPermutation

def equivariantSinkPoolBase {owner : V → I} {tailPermutation : LabelIso V V}
    {headPermutation : LabelIso I I} {poolPermutation : LabelIso P P}
    (graph : EquivariantReachableSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation) :
    ReachableSinkPoolHeaderGraph P owner :=
  (⟨graph.fst.val.val, graph.fst.property⟩, graph.snd.val)

noncomputable def equivariantReachableSinkPoolHeaderGraphListing (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    FiniteListing (EquivariantReachableSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation) :=
  productListing (equivariantReachablePoolHeaderGraphListing pools tails heads owner
    tailPermutation headPermutation poolPermutation) (invariantPredicateListing tails tailPermutation)

abbrev EquivariantCoReachSinkPoolHeaderGraph (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  {graph : EquivariantReachableSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation //
    ∀ head, SinkPoolCoReached (equivariantSinkPoolBase graph) head}

noncomputable def equivariantCoReachSinkPoolHeaderGraphListing (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    FiniteListing (EquivariantCoReachSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation) :=
  subtypeListing (equivariantReachableSinkPoolHeaderGraphListing pools tails heads owner
    tailPermutation headPermutation poolPermutation) _

abbrev FixedCoReachSinkPoolHeaderGraph (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  {graph : CoReachSinkPoolHeaderGraph P owner //
    PoolHeaderPermutationInvariant owner tailPermutation headPermutation poolPermutation graph.val.fst.val ∧
      (∀ tail, graph.val.snd tail ↔ graph.val.snd (tailPermutation.forward tail))}

noncomputable def fixedCoReachSinkPoolHeaderGraphListing (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    FiniteListing (FixedCoReachSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation) :=
  subtypeListing (coReachSinkPoolHeaderGraphListing pools tails heads owner) _

/-- The component representation is bijective with the literal invariant
co-reaching graph population; it does not assume a counting recurrence. -/
def equivariantCoReachSinkPoolLabels (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    LabelIso (EquivariantCoReachSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation)
      (FixedCoReachSinkPoolHeaderGraph owner tailPermutation headPermutation poolPermutation) where
  forward graph := ⟨⟨equivariantSinkPoolBase graph.val, graph.property⟩,
    graph.val.fst.val.property, graph.val.snd.property⟩
  backward graph := ⟨(⟨⟨graph.val.val.fst.val, graph.property.1⟩, graph.val.val.fst.property⟩,
    ⟨graph.val.val.snd, graph.property.2⟩), graph.val.property⟩
  left_inverse _graph := Subtype.ext rfl
  right_inverse _graph := Subtype.ext rfl

theorem equivariant_co_reach_sink_pool_literal_count (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    finiteCardinality ⟨equivariantCoReachSinkPoolHeaderGraphListing pools tails heads owner
      tailPermutation headPermutation poolPermutation⟩ =
    finiteCardinality ⟨fixedCoReachSinkPoolHeaderGraphListing pools tails heads owner
      tailPermutation headPermutation poolPermutation⟩ := by
  let labels := equivariantCoReachSinkPoolLabels owner tailPermutation headPermutation poolPermutation
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem equivariant_reachable_sink_pool_header_count (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    finiteCardinality ⟨equivariantReachableSinkPoolHeaderGraphListing pools tails heads owner
      tailPermutation headPermutation poolPermutation⟩ =
    finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner
      tailPermutation headPermutation poolPermutation⟩ *
      2 ^ (quotientListing tails (permutationOrbitSetoid tailPermutation)).elements.length := by
  rw [cardinality_product ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner
    tailPermutation headPermutation poolPermutation⟩ ⟨invariantPredicateListing tails tailPermutation⟩,
    invariant_predicate_orbit_count tails tailPermutation]

end ReducibleFlow.Formal

