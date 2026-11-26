module
public import LevelAllocationGraftPhysicalTransport

@[expose] public section

/-! The canonical listing-coordinate color isomorphism in the reverse
direction is the actual inverse, not an independent existence witness. -/
namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {W : Type w} {I : Type z}

theorem equal_size_label_iso_reverse (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) :
    equalSizeLabelIso target source same.symm = (equalSizeLabelIso source target same).symm := by
  apply label_iso_ext
  intro vertex
  rfl

theorem equal_color_size_labels_reverse (source : FiniteListing V) (target : FiniteListing W)
    (sourceTag : V → I) (targetTag : W → I)
    (same : ∀ tag, (tagFiberListing source sourceTag tag).elements.length =
      (tagFiberListing target targetTag tag).elements.length) :
    (equalColorSizeLabels target source targetTag sourceTag (fun tag => (same tag).symm)).val =
      (equalColorSizeLabels source target sourceTag targetTag same).val.symm := by
  apply label_iso_ext
  intro vertex
  rfl

theorem level_allocation_labels_reverse {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures) :
    (levelAllocationStratumLabelIso listing colors signatures second first).val =
      (levelAllocationStratumLabelIso listing colors signatures first second).val.symm := by
  apply label_iso_ext
  intro vertex
  rfl

end ReducibleFlow.Formal

