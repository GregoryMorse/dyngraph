module
public import LevelRefinedSourceAllocationIndependentConvolution

@[expose] public section

/-! Complete native numeric signature and supported-word loops. Both
coordinate maps cover every original bounded signature, including zero data. -/
namespace ReducibleFlow.Formal

abbrev LevelBoundedSlotSignatureCoordinates (k : Nat) :=
  Fin (k + 1) × (Fin (k + 1) × (Fin (k + 1) × (Bool × LevelSlotRootColor)))

def levelBoundedSlotSignatureCoordinatesListing (k : Nat) : FiniteListing (LevelBoundedSlotSignatureCoordinates k) :=
  productListing (finListing (k + 1)) (productListing (finListing (k + 1))
    (productListing (finListing (k + 1)) (productListing boolListing levelSlotRootColorListing)))

def levelBoundedSlotSignatureCoordinatesLabels (k : Nat) :
    LabelIso (LevelBoundedSlotSignatureCoordinates k) (LevelBoundedSlotSignature k) where
  forward := fun cell => ⟨⟨cell.1.val, cell.2.1.val, cell.2.2.1.val, cell.2.2.2.1, cell.2.2.2.2⟩,
    (by change cell.1.val ≤ k; have bound := cell.1.isLt; omega),
    (by change cell.2.1.val ≤ k; have bound := cell.2.1.isLt; omega),
    (by change cell.2.2.1.val ≤ k; have bound := cell.2.2.1.isLt; omega)⟩
  backward := fun signature =>
    (⟨signature.val.size, Nat.lt_succ_of_le signature.property.1⟩,
      ⟨signature.val.markCount, Nat.lt_succ_of_le signature.property.2.1⟩,
      ⟨signature.val.childCount, Nat.lt_succ_of_le signature.property.2.2⟩,
      signature.val.absorbed, signature.val.rootColor)
  left_inverse := fun _ => rfl
  right_inverse := fun _ => Subtype.ext (level_slot_signature_ext rfl rfl rfl rfl rfl)

def levelBoundedSlotSignatureExecutableListing (k : Nat) : FiniteListing (LevelBoundedSlotSignature k) := by
  let coordinates := levelBoundedSlotSignatureCoordinatesListing k
  let labels := levelBoundedSlotSignatureCoordinatesLabels k
  refine ⟨coordinates.elements.map labels.forward, ?_, ?_⟩
  · apply nodup_map_on coordinates.nodup
    intro first second _ _ same
    have original := congrArg labels.backward same
    simpa only [labels.left_inverse] using original
  · intro signature
    exact List.mem_map.mpr ⟨labels.backward signature, coordinates.complete _, labels.right_inverse signature⟩

theorem level_bounded_slot_signature_executable_weighted_sum (k : Nat) (weight : LevelBoundedSlotSignature k → Nat) :
    ((levelBoundedSlotSignatureExecutableListing k).elements.map weight).sum =
      ((levelBoundedSlotSignatureListing k).elements.map weight).sum :=
  weighted_sum_relabel (levelBoundedSlotSignatureExecutableListing k) (levelBoundedSlotSignatureListing k)
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ weight weight (fun _ => rfl)

def levelSlotSignatureWordExecutableListing (k c : Nat) : FiniteListing (LevelSlotSignatureWord k c) :=
  computableSubtypeListing
    (computablePiListing (finListing c) (fun _ => levelBoundedSlotSignatureExecutableListing k)
      (fun _ => levelBoundedSlotSignatureZero k))
    (fun word => ∀ i, 0 < (word i).val.size ∧
      (word i).val.markCount + (word i).val.childCount + bitValue (word i).val.absorbed ≤ (word i).val.size)

theorem level_slot_signature_word_executable_weighted_sum (k c : Nat) (weight : LevelSlotSignatureWord k c → Nat) :
    ((levelSlotSignatureWordExecutableListing k c).elements.map weight).sum =
      ((levelSlotSignatureWordListing k c).elements.map weight).sum :=
  weighted_sum_relabel (levelSlotSignatureWordExecutableListing k c) (levelSlotSignatureWordListing k c)
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ weight weight (fun _ => rfl)

theorem level_slot_signature_word_recursive_decrease {k c : Nat} (word : LevelSlotSignatureWord k c) (i : Fin c) :
    (word.val i).val.size - 1 < k := by
  have positive := (word.property i).1
  have bound := (word.val i).property.1
  omega

end ReducibleFlow.Formal

