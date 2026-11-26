module
public import EquivariantEmptyInventoryCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p
variable {V : Type u} {I : Type w} {P : Type p}

def emptyEquivariantMarkedSinkHeaderGraph (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (empty : ∀ _ : I, False) :
    EquivariantMarkedSinkHeaderGraph owner marked tailPermutation headPermutation :=
  ⟨⟨emptyAcyclicHeaderGraph owner, fun head => False.elim (empty head)⟩, fun _ _ => Iff.rfl⟩

theorem equivariant_marked_sink_header_empty_count (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (empty : ∀ _ : I, False) :
    finiteCardinality ⟨equivariantMarkedSinkHeaderGraphListing tails heads owner marked tailPermutation headPermutation⟩ = 1 := by
  apply finite_listing_unique_cardinality
    (equivariantMarkedSinkHeaderGraphListing tails heads owner marked tailPermutation headPermutation)
    (emptyEquivariantMarkedSinkHeaderGraph owner marked tailPermutation headPermutation empty)
  intro graph
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext tail head
  exact False.elim (empty head)

def emptyEquivariantMarkedPoolHeaderGraph (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (empty : ∀ _ : I, False) : EquivariantMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation :=
  ⟨emptyEquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation,
    fun head => False.elim (empty head)⟩

def emptyEquivariantReachableMarkedPoolHeaderGraph (owner : V → I) (marked : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (empty : ∀ _ : I, False) :
    EquivariantReachableMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation :=
  ⟨emptyEquivariantMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation empty,
    fun head => False.elim (empty head)⟩

theorem equivariant_marked_pool_header_empty_count (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing I) (owner : V → I) (marked : I → Prop) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) (empty : ∀ _ : I, False) :
    finiteCardinality ⟨equivariantMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation⟩ = 1 := by
  apply finite_listing_unique_cardinality
    (equivariantMarkedPoolHeaderGraphListing pools tails heads owner marked tailPermutation headPermutation poolPermutation)
    (emptyEquivariantMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation empty)
  intro graph
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext tail head
    exact False.elim (empty head)
  · funext pool head
    exact False.elim (empty head)

theorem equivariant_reachable_marked_pool_header_empty_count (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing I) (owner : V → I) (marked : I → Prop) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) (empty : ∀ _ : I, False) :
    finiteCardinality ⟨equivariantReachableMarkedPoolHeaderGraphListing pools tails heads owner marked
      tailPermutation headPermutation poolPermutation⟩ = 1 := by
  apply finite_listing_unique_cardinality
    (equivariantReachableMarkedPoolHeaderGraphListing pools tails heads owner marked tailPermutation headPermutation poolPermutation)
    (emptyEquivariantReachableMarkedPoolHeaderGraph owner marked tailPermutation headPermutation poolPermutation empty)
  intro graph
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext tail head
    exact False.elim (empty head)
  · funext pool head
    exact False.elim (empty head)

end ReducibleFlow.Formal

