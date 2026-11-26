module
public import LevelSignatureAllocationListMaps

@[expose] public section

/-! Each indexed numerical stratum has the genuine executable complete
label factor. The finite signature sum counts all original allocations. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

noncomputable def levelSignatureAllocationStratumListing (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) (signatures : Fin c → LevelSlotSignature) :
    FiniteListing (LevelSignatureAllocationStratum listing h marks children ret c signatures) :=
  subtypeListing (levelColoredSlotArrayListing listing colors c) _

theorem level_signature_allocation_stratum_count (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) (signatures : Fin c → LevelSlotSignature) :
    finiteCardinality ⟨levelSignatureAllocationStratumListing listing colors c signatures⟩ =
    levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures) := by
  have transported := cardinality_bijection
    ⟨levelSignatureAllocationStratumListing listing colors c signatures⟩
    ⟨levelCompleteFixedSlotArrayListing listing h marks children ret (List.ofFn signatures)⟩
    (levelSignatureAllocationToList listing h marks children ret c signatures)
    (levelSignatureAllocationFromList listing h marks children ret c signatures)
    (level_signature_allocation_list_roundtrip listing h marks children ret c signatures)
    (level_signature_list_allocation_roundtrip listing h marks children ret c signatures)
  exact transported.trans (level_complete_fixed_slot_array_count listing colors (List.ofFn signatures))

noncomputable def levelSignatureAllocationsListing (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) :
    FiniteListing (LevelSignatureAllocations listing h marks children ret c) :=
  sigmaListing (levelSlotSignatureWordListing (listing.elements.length - 1) c)
    (fun word => levelSignatureAllocationStratumListing listing colors c (fun i => (word.val i).val))

theorem level_allocation_signature_count_sum (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) :
    finiteCardinality ⟨levelColoredSlotArrayListing listing colors c⟩ =
    ((levelSlotSignatureWordListing (listing.elements.length - 1) c).elements.map (fun word =>
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word))).sum := by
  have transported := cardinality_bijection
    ⟨levelColoredSlotArrayListing listing colors c⟩ ⟨levelSignatureAllocationsListing listing colors c⟩
    (levelAllocationSignatureLabels listing colors c).forward (levelAllocationSignatureLabels listing colors c).backward
    (level_signature_allocation_roundtrip listing colors c) (level_allocation_signature_roundtrip listing colors c)
  have grouped := cardinality_sigma (levelSlotSignatureWordListing (listing.elements.length - 1) c)
    (fun word => ⟨levelSignatureAllocationStratumListing listing colors c (fun i => (word.val i).val)⟩)
    ⟨levelSignatureAllocationsListing listing colors c⟩
  simp only [level_signature_allocation_stratum_count listing colors c] at grouped
  exact transported.trans grouped

end ReducibleFlow.Formal

