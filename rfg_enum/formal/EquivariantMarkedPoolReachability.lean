module
public import EquivariantMarkedSinkInventoryConvolution
public import EquivariantPoolReachability

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {I : Type v} {P : Type p}

abbrev EquivariantMarkedPoolHeaderGraph (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  {graph : EquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation //
    MarkedHeaderSinks owner graph.val.fst.val marked}

abbrev EquivariantReachableMarkedPoolHeaderGraph (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  {graph : EquivariantMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation //
    ∀ head, PoolHeaderReached graph.val.val head}

abbrev EquivariantExactMarkedPoolHeaderGraph (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (required : I → Prop) :=
  {graph : EquivariantMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation //
    ∀ head, PoolHeaderReached graph.val.val head ↔ required head}

noncomputable def equivariantMarkedPoolHeaderGraphListing
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    FiniteListing (EquivariantMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation) :=
  subtypeListing (equivariantPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation) _

noncomputable def equivariantReachableMarkedPoolHeaderGraphListing
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    FiniteListing (EquivariantReachableMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation) :=
  subtypeListing (equivariantMarkedPoolHeaderGraphListing pools tails heads owner marked tailPermutation headPermutation poolPermutation) _

noncomputable def equivariantExactMarkedPoolHeaderGraphListing
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) (required : I → Prop) :
    FiniteListing (EquivariantExactMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation required) :=
  subtypeListing (equivariantMarkedPoolHeaderGraphListing pools tails heads owner marked tailPermutation headPermutation poolPermutation) _

def equivariantMarkedPoolHeaderLabels (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    LabelIso (EquivariantMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation)
      (EquivariantMarkedSinkHeaderGraph owner marked tailPermutation headPermutation ×
        InvariantPredicate (poolPermutation.product headPermutation)) where
  forward graph := (⟨⟨graph.val.val.fst, graph.property⟩, graph.val.property.1⟩,
    ⟨fun pair => graph.val.val.snd pair.fst pair.snd, fun pair => graph.val.property.2 pair.fst pair.snd⟩)
  backward data := ⟨⟨(data.fst.val.val, fun pool head => data.snd.val (pool, head)),
    data.fst.property, fun pool head => data.snd.property (pool, head)⟩, data.fst.val.property⟩
  left_inverse _ := Subtype.ext (Subtype.ext rfl)
  right_inverse _ := Prod.ext (Subtype.ext (Subtype.ext rfl)) (Subtype.ext rfl)

theorem equivariant_marked_pool_header_count
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    finiteCardinality ⟨equivariantMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation⟩ =
      finiteCardinality ⟨equivariantMarkedSinkHeaderGraphListing tails heads owner marked tailPermutation headPermutation⟩ *
        finiteCardinality ⟨invariantPredicateListing (productListing pools heads) (poolPermutation.product headPermutation)⟩ := by
  let core := equivariantMarkedSinkHeaderGraphListing tails heads owner marked tailPermutation headPermutation
  let feeds := invariantPredicateListing (productListing pools heads) (poolPermutation.product headPermutation)
  let labels := equivariantMarkedPoolHeaderLabels owner marked tailPermutation headPermutation poolPermutation
  exact (cardinality_bijection _ ⟨productListing core feeds⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (cardinality_product ⟨core⟩ ⟨feeds⟩ _)

abbrev EquivariantMarkedPoolReachedMarks (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  Sigma (fun required : InvariantPredicate headPermutation =>
    EquivariantExactMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation required.val)

def equivariantMarkedPoolToReachedMarks (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (graph : EquivariantMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation) :
    EquivariantMarkedPoolReachedMarks owner marked tailPermutation headPermutation poolPermutation :=
  ⟨equivariantPoolReachedPredicate owner tailPermutation headPermutation poolPermutation commutes graph.val,
    ⟨graph, fun _ => Iff.rfl⟩⟩

def equivariantMarkedReachedMarksToPool (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (data : EquivariantMarkedPoolReachedMarks owner marked tailPermutation headPermutation poolPermutation) :
    EquivariantMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation :=
  data.snd.val

theorem equivariant_marked_pool_reached_marks_roundtrip (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (graph : EquivariantMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation) :
    equivariantMarkedReachedMarksToPool owner marked tailPermutation headPermutation poolPermutation
      (equivariantMarkedPoolToReachedMarks owner marked tailPermutation headPermutation poolPermutation commutes graph) = graph := rfl

theorem equivariant_marked_reached_marks_pool_roundtrip (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (data : EquivariantMarkedPoolReachedMarks owner marked tailPermutation headPermutation poolPermutation) :
    equivariantMarkedPoolToReachedMarks owner marked tailPermutation headPermutation poolPermutation commutes
      (equivariantMarkedReachedMarksToPool owner marked tailPermutation headPermutation poolPermutation data) = data := by
  rcases data with ⟨required, graph, property⟩
  have same : equivariantPoolReachedPredicate owner tailPermutation headPermutation poolPermutation commutes graph.val = required :=
    Subtype.ext (funext (fun head => propext (property head)))
  cases same
  rfl

theorem equivariant_marked_pool_exact_reached_sum
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v)) :
    finiteCardinality ⟨equivariantMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation⟩ =
      ((invariantPredicateListing heads headPermutation).elements.map (fun required =>
        finiteCardinality ⟨equivariantExactMarkedPoolHeaderGraphListing pools tails heads owner marked
          tailPermutation headPermutation poolPermutation required.val⟩)).sum := by
  let requirements := invariantPredicateListing heads headPermutation
  let fibers := fun required : InvariantPredicate headPermutation =>
    equivariantExactMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation required.val
  let data := sigmaListing requirements fibers
  have counted := cardinality_bijection
    ⟨equivariantMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation⟩ ⟨data⟩
    (equivariantMarkedPoolToReachedMarks owner marked tailPermutation headPermutation poolPermutation commutes)
    (equivariantMarkedReachedMarksToPool owner marked tailPermutation headPermutation poolPermutation)
    (equivariant_marked_pool_reached_marks_roundtrip owner marked tailPermutation headPermutation poolPermutation commutes)
    (equivariant_marked_reached_marks_pool_roundtrip owner marked tailPermutation headPermutation poolPermutation commutes)
  exact counted.trans (cardinality_sigma requirements (fun required => ⟨fibers required⟩) ⟨data⟩)

end ReducibleFlow.Formal

