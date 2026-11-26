module
public import LevelMarkedSignatureDecorationFamilies

@[expose] public section

/-! Genuine original-source weighted sums over complete finite signature
support, with the actual counted allocation stratum inside each word. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (selected : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret → Prop)
  (colors : LevelSlotColorSpec h marks children ret)

noncomputable def levelMarkedSignatureWordDecorationsListing
    (word : LevelSlotSignatureWord (listing.elements.length - 1) c) :
    FiniteListing (Sigma (fun allocation : LevelSignatureAllocationStratum listing h marks children ret c
      (fun i => (word.val i).val) => LevelMarkedAllocationDecorationFiber listing h marks children ret c selected colors allocation.val)) :=
  sigmaListing (levelSignatureAllocationStratumListing listing colors c (fun i => (word.val i).val))
    (fun allocation => levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val)

noncomputable def levelMarkedSignatureDecorationsListing :
    FiniteListing (LevelMarkedSignatureDecorations listing h marks children ret c selected colors) :=
  sigmaListing (levelSlotSignatureWordListing (listing.elements.length - 1) c)
    (levelMarkedSignatureWordDecorationsListing listing h marks children ret c selected colors)

theorem level_marked_ordered_signature_sum :
    finiteCardinality ⟨levelMarkedOrderedConeDecorationsListing listing h (fun v => marks v ∨ children v) ret c selected⟩ =
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      ((levelSignatureAllocationStratumListing listing colors c (fun i => (word.val i).val)).elements.map (fun allocation =>
        finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩)).sum)).sum := by
  have transported := cardinality_bijection
    ⟨levelMarkedOrderedConeDecorationsListing listing h (fun v => marks v ∨ children v) ret c selected⟩
    ⟨levelMarkedSignatureDecorationsListing listing h marks children ret c selected colors⟩
    (levelMarkedSignatureDecorationLabels listing h marks children ret c selected colors).forward
    (levelMarkedSignatureDecorationLabels listing h marks children ret c selected colors).backward
    (level_marked_signature_original_roundtrip listing h marks children ret c selected colors)
    (level_marked_signature_decorated_roundtrip listing h marks children ret c selected colors)
  have grouped := cardinality_sigma (levelSlotSignatureWordListing (listing.elements.length - 1) c)
    (fun word => ⟨levelMarkedSignatureWordDecorationsListing listing h marks children ret c selected colors word⟩)
    ⟨levelMarkedSignatureDecorationsListing listing h marks children ret c selected colors⟩
  have each (word : LevelSlotSignatureWord (listing.elements.length - 1) c) :
      finiteCardinality ⟨levelMarkedSignatureWordDecorationsListing listing h marks children ret c selected colors word⟩ =
      ((levelSignatureAllocationStratumListing listing colors c (fun i => (word.val i).val)).elements.map (fun allocation =>
        finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩)).sum :=
    cardinality_sigma (levelSignatureAllocationStratumListing listing colors c (fun i => (word.val i).val))
      (fun allocation => ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩)
      ⟨levelMarkedSignatureWordDecorationsListing listing h marks children ret c selected colors word⟩
  simp only [each] at grouped
  exact transported.trans grouped

theorem level_marked_graph_signature_sum_scaled :
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun v => marks v ∨ children v) ret c selected⟩ * Factorial c =
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      ((levelSignatureAllocationStratumListing listing colors c (fun i => (word.val i).val)).elements.map (fun allocation =>
        finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩)).sum)).sum := by
  rw [← level_marked_ordered_cone_decorations_scaled listing h (fun v => marks v ∨ children v) ret c selected]
  exact level_marked_ordered_signature_sum listing h marks children ret c selected colors

theorem level_marked_graph_signature_sum_quotient :
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      ((levelSignatureAllocationStratumListing listing colors c (fun i => (word.val i).val)).elements.map (fun allocation =>
        finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩)).sum)).sum / Factorial c =
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun v => marks v ∨ children v) ret c selected⟩ := by
  rw [← level_marked_graph_signature_sum_scaled listing h marks children ret c selected colors]
  exact Nat.mul_div_cancel _ (factorial_positive c)

end ReducibleFlow.Formal

