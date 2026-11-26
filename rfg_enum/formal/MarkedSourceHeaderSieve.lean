module
public import MarkedRemainderSourceLayers
public import HeaderSourceSieve
public import AcyclicRegionAssemblies
public import EmptyMassAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {I : Type v}

def unionSourceMarks (first second : I → Prop) : I → Prop := fun head => first head ∨ second head

abbrev MarkedHeaderSourceSelection (heads : FiniteListing I) (owner : V → I)
    (marked selected : I → Prop) :=
  {graph : MarkedSourceHeaderGraph owner marked //
    SelectionHit heads.elements (fun head => Source (headerCondensation owner graph.val.val) head) selected}

def markedHeaderSourceSelectionLabels (heads : FiniteListing I) (owner : V → I)
    (marked selected : I → Prop) :
    LabelIso (MarkedHeaderSourceSelection heads owner marked selected)
      (MarkedSourceHeaderGraph owner (unionSourceMarks marked selected)) where
  forward graph := ⟨graph.val.val, fun head hit =>
    hit.elim (graph.val.property head) (graph.property head (heads.complete head))⟩
  backward graph := ⟨⟨graph.val, fun head hit => graph.property head (Or.inl hit)⟩,
    fun head _ hit => graph.property head (Or.inr hit)⟩
  left_inverse := fun _ => Subtype.ext (Subtype.ext rfl)
  right_inverse := fun _ => Subtype.ext rfl

theorem marked_header_source_selection_count (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked selected : I → Prop) :
    finiteCardinality ⟨selectedEventListing (markedSourceHeaderGraphListing tails heads owner marked) heads
      (fun graph head => Source (headerCondensation owner graph.val.val) head) selected⟩ =
      finiteCardinality ⟨markedSourceHeaderGraphListing tails heads owner (unionSourceMarks marked selected)⟩ :=
  cardinality_bijection _ _ (markedHeaderSourceSelectionLabels heads owner marked selected).forward
    (markedHeaderSourceSelectionLabels heads owner marked selected).backward
    (markedHeaderSourceSelectionLabels heads owner marked selected).left_inverse
    (markedHeaderSourceSelectionLabels heads owner marked selected).right_inverse

theorem marked_source_header_count_sieve (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop) (nonempty : Nonempty I) :
    (finiteCardinality ⟨markedSourceHeaderGraphListing tails heads owner marked⟩ : Int) =
      ((predicateCandidates heads.elements).map (fun selected =>
        (if selectionSize heads.elements selected = 0 then 0 else
          AlternatingSign (selectionSize heads.elements selected + 1)) *
        (finiteCardinality ⟨markedSourceHeaderGraphListing tails heads owner
          (unionSourceMarks marked selected)⟩ : Int))).sum := by
  have actual := source_population_count_sieve (markedSourceHeaderGraphListing tails heads owner marked) heads
    (fun graph => headerCondensation owner graph.val.val) (fun graph => graph.val.property.2) nonempty
  refine actual.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [marked_header_source_selection_count tails heads owner marked selected]

def emptyMarkedSourceHeaderGraph (owner : V → I) (marked : I → Prop) :
    MarkedSourceHeaderGraph owner marked :=
  ⟨emptyAcyclicHeaderGraph owner, fun _ _ _ edge => False.elim edge.choose_spec.2⟩

theorem marked_source_header_empty_heads_count (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (marked : I → Prop) (empty : ∀ _ : I, False) :
    finiteCardinality ⟨markedSourceHeaderGraphListing tails heads owner marked⟩ = 1 := by
  have unique : ∀ graph : MarkedSourceHeaderGraph owner marked,
      graph = emptyMarkedSourceHeaderGraph owner marked := by
    intro graph
    apply Subtype.ext
    apply Subtype.ext
    funext tail head
    exact False.elim (empty head)
  have entries := finite_listing_unique (markedSourceHeaderGraphListing tails heads owner marked)
    (emptyMarkedSourceHeaderGraph owner marked) unique
  rw [cardinality_from_listing _ (markedSourceHeaderGraphListing tails heads owner marked), entries]
  rfl

end ReducibleFlow.Formal

