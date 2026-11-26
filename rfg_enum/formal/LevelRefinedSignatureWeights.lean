module
public import LevelAllocationRefinedFiberLabels

@[expose] public section

/-! The genuine constant refined decoration weight factors from every
complete original allocation stratum, including empty/invalid strata.
This weight is still an original fiber cardinality, not a native evaluator. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)

local notation "selected" => levelMarkedRefinedGraphSelection listing h marks children ret entryKey childHistogram returnIn

noncomputable def levelRefinedSignatureWeight : Nat :=
  match (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | [] => 0
  | allocation :: _ =>
      finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩

theorem level_refined_signature_weight_factor :
    ((levelSignatureAllocationStratumListing listing colors c signatures).elements.map (fun allocation =>
      finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩)).sum =
    levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures) *
      levelRefinedSignatureWeight listing colors signatures entryKey childHistogram returnIn := by
  let allocations := levelSignatureAllocationStratumListing listing colors c signatures
  let weight := fun allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures =>
    finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩
  have count : allocations.elements.length =
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures) :=
    (cardinality_from_listing ⟨allocations⟩ allocations).symm.trans
      (level_signature_allocation_stratum_count listing colors c signatures)
  change (allocations.elements.map weight).sum = _ * (match allocations.elements with | [] => 0 | allocation :: _ => weight allocation)
  cases listed : allocations.elements with
  | nil =>
      simp only [listed, List.length_nil] at count
      rw [← count]
      rfl
  | cons representative rest =>
      have equalMaps : allocations.elements.map weight = allocations.elements.map (fun _ => weight representative) :=
        List.map_congr_left (fun allocation _ =>
          level_allocation_refined_fiber_count listing colors signatures allocation representative entryKey childHistogram returnIn)
      have constant := congrArg List.sum equalMaps
      rw [sum_map_constant, count] at constant
      simpa only [listed] using constant

end ReducibleFlow.Formal

