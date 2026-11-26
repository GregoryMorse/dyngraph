module
public import LevelAllocationRecursiveComponentCounts

@[expose] public section

/-! The constant ORIGINAL source signature weight is the complete
independent assembly/recursive-content/escape sum, with the actual graph
query retained. This is a mathematical counting bridge, not a native DP. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
variable (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
  (signatures : Fin c → LevelSlotSignature)
  (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat)

noncomputable def levelRecursiveSignatureAssemblyContentWeight : Nat :=
  match (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | [] => 0
  | allocation :: _ =>
      let partition := ((levelCompleteIndexedAllocationLabels colors).backward allocation.val).val.partition
      ((levelPartialRecursiveAssemblyListing listing partition (fun vertex => marks vertex ∨ children vertex) ret).elements.map (fun assembly =>
        ((levelPartialRecursiveContentsListing listing partition (fun vertex => marks vertex ∨ children vertex) ret).elements.map (fun contents =>
          finiteCardinality ⟨levelPartialRecursiveSelectedBitsListing listing partition (fun vertex => marks vertex ∨ children vertex) ret
            (levelActualRefinedKeySelection listing h children ret entryKey childHistogram returnIn) assembly contents⟩)).sum)).sum

theorem level_refined_signature_recursive_assembly_content :
    levelRefinedSignatureWeight listing colors signatures entryKey childHistogram returnIn =
      levelRecursiveSignatureAssemblyContentWeight listing colors signatures entryKey childHistogram returnIn := by
  unfold levelRefinedSignatureWeight levelRecursiveSignatureAssemblyContentWeight
  cases choices : (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | nil => rfl
  | cons allocation rest =>
      exact level_allocation_recursive_assembly_content_sum listing colors allocation.val entryKey childHistogram returnIn

theorem level_refined_signature_recursive_factor :
    ((levelSignatureAllocationStratumListing listing colors c signatures).elements.map (fun allocation =>
      finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c
        (levelMarkedRefinedGraphSelection listing h marks children ret entryKey childHistogram returnIn) colors allocation.val⟩)).sum =
    levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures) *
      levelRecursiveSignatureAssemblyContentWeight listing colors signatures entryKey childHistogram returnIn := by
  rw [← level_refined_signature_recursive_assembly_content listing colors signatures entryKey childHistogram returnIn]
  exact level_refined_signature_weight_factor listing colors signatures entryKey childHistogram returnIn

end ReducibleFlow.Formal

