module
public import LevelMarkedAllocationDecorationFamilies

@[expose] public section

/-! Genuine weighted source counting over complete original allocations.
Each weight is the cardinality of independent original decoration data. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (selected : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret → Prop)
  (colors : LevelSlotColorSpec h marks children ret)

theorem level_marked_allocation_original_roundtrip
    (ordered : LevelMarkedOrderedConeDecorations listing h (fun v => marks v ∨ children v) ret c selected) :
    (levelMarkedAllocationDecorationLabels listing h marks children ret c selected colors).backward
      ((levelMarkedAllocationDecorationLabels listing h marks children ret c selected colors).forward ordered) = ordered :=
  (levelMarkedAllocationDecorationLabels listing h marks children ret c selected colors).left_inverse ordered

theorem level_marked_allocation_decorated_roundtrip
    (decorated : LevelMarkedAllocationDecorations listing h marks children ret c selected colors) :
    (levelMarkedAllocationDecorationLabels listing h marks children ret c selected colors).forward
      ((levelMarkedAllocationDecorationLabels listing h marks children ret c selected colors).backward decorated) = decorated :=
  (levelMarkedAllocationDecorationLabels listing h marks children ret c selected colors).right_inverse decorated

noncomputable def levelMarkedAllocationDecorationsListing :
    FiniteListing (LevelMarkedAllocationDecorations listing h marks children ret c selected colors) :=
  listingFromCover
    ((levelMarkedOrderedConeDecorationsListing listing h (fun v => marks v ∨ children v) ret c selected).elements.map
      (levelMarkedAllocationDecorationLabels listing h marks children ret c selected colors).forward)
    (fun decorated => List.mem_map.mpr
      ⟨(levelMarkedAllocationDecorationLabels listing h marks children ret c selected colors).backward decorated,
        (levelMarkedOrderedConeDecorationsListing listing h (fun v => marks v ∨ children v) ret c selected).complete _,
        level_marked_allocation_decorated_roundtrip listing h marks children ret c selected colors decorated⟩)

noncomputable def levelMarkedAllocationDecorationFiberListing
    (allocation : LevelColoredSlotArray h marks children ret c) :
    FiniteListing (LevelMarkedAllocationDecorationFiber listing h marks children ret c selected colors allocation) := by
  let total := levelMarkedAllocationDecorationsListing listing h marks children ret c selected colors
  let slice := subtypeListing total (fun decorated => decorated.fst = allocation)
  let project : {decorated : LevelMarkedAllocationDecorations listing h marks children ret c selected colors //
      decorated.fst = allocation} → LevelMarkedAllocationDecorationFiber listing h marks children ret c selected colors allocation :=
    fun decorated => decorated.property ▸ decorated.val.snd
  refine listingFromCover (slice.elements.map project) ?_
  intro decoration
  exact List.mem_map.mpr ⟨⟨⟨allocation, decoration⟩, rfl⟩, slice.complete _, rfl⟩

theorem level_marked_ordered_allocation_sum :
    finiteCardinality ⟨levelMarkedOrderedConeDecorationsListing listing h (fun v => marks v ∨ children v) ret c selected⟩ =
    ((levelColoredSlotArrayListing listing colors c).elements.map (fun allocation =>
      finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation⟩)).sum := by
  have transported := cardinality_bijection
    ⟨levelMarkedOrderedConeDecorationsListing listing h (fun v => marks v ∨ children v) ret c selected⟩
    ⟨levelMarkedAllocationDecorationsListing listing h marks children ret c selected colors⟩
    (levelMarkedAllocationDecorationLabels listing h marks children ret c selected colors).forward
    (levelMarkedAllocationDecorationLabels listing h marks children ret c selected colors).backward
    (level_marked_allocation_original_roundtrip listing h marks children ret c selected colors)
    (level_marked_allocation_decorated_roundtrip listing h marks children ret c selected colors)
  exact transported.trans (cardinality_sigma (levelColoredSlotArrayListing listing colors c)
    (fun allocation => ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation⟩)
    ⟨levelMarkedAllocationDecorationsListing listing h marks children ret c selected colors⟩)

theorem level_marked_graph_allocation_sum_scaled :
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun v => marks v ∨ children v) ret c selected⟩ * Factorial c =
    ((levelColoredSlotArrayListing listing colors c).elements.map (fun allocation =>
      finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation⟩)).sum := by
  rw [← level_marked_ordered_cone_decorations_scaled listing h (fun v => marks v ∨ children v) ret c selected]
  exact level_marked_ordered_allocation_sum listing h marks children ret c selected colors

theorem level_marked_graph_allocation_sum_quotient :
    ((levelColoredSlotArrayListing listing colors c).elements.map (fun allocation =>
      finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation⟩)).sum / Factorial c =
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun v => marks v ∨ children v) ret c selected⟩ := by
  rw [← level_marked_graph_allocation_sum_scaled listing h marks children ret c selected colors]
  exact Nat.mul_div_cancel _ (factorial_positive c)

end ReducibleFlow.Formal

