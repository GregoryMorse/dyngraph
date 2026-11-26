module
public import LevelAllocationSignatureBounds

@[expose] public section

/-! Finite arithmetic support for full signature words at arbitrary
parent size. Actual source bounds prove support completeness. -/
namespace ReducibleFlow.Formal

def levelSlotRootColorListing : FiniteListing LevelSlotRootColor where
  elements := [.mark, .child, .filler]
  nodup := by simp
  complete := by intro color; cases color <;> simp

abbrev LevelBoundedSlotSignature (k : Nat) :=
  {signature : LevelSlotSignature // signature.size ≤ k ∧ signature.markCount ≤ k ∧ signature.childCount ≤ k}

def levelBoundedSlotSignatureZero (k : Nat) : LevelBoundedSlotSignature k :=
  ⟨⟨0, 0, 0, false, .mark⟩, Nat.zero_le k, Nat.zero_le k, Nat.zero_le k⟩

noncomputable def levelBoundedSlotSignatureListing (k : Nat) : FiniteListing (LevelBoundedSlotSignature k) := by
  let coordinates := productListing (finListing (k + 1)) (productListing (finListing (k + 1))
    (productListing (finListing (k + 1)) (productListing boolListing levelSlotRootColorListing)))
  let read : Fin (k + 1) × (Fin (k + 1) × (Fin (k + 1) × (Bool × LevelSlotRootColor))) → LevelBoundedSlotSignature k :=
    fun cell => ⟨⟨cell.1.val, cell.2.1.val, cell.2.2.1.val, cell.2.2.2.1, cell.2.2.2.2⟩,
      (by change cell.1.val ≤ k; have bounded := cell.1.isLt; omega),
      (by change cell.2.1.val ≤ k; have bounded := cell.2.1.isLt; omega),
      (by change cell.2.2.1.val ≤ k; have bounded := cell.2.2.1.isLt; omega)⟩
  refine listingFromCover (coordinates.elements.map read) ?_
  intro signature
  have bounds := signature.property
  let cell : Fin (k + 1) × (Fin (k + 1) × (Fin (k + 1) × (Bool × LevelSlotRootColor))) :=
    (⟨signature.val.size, by omega⟩, (⟨signature.val.markCount, by omega⟩,
      (⟨signature.val.childCount, by omega⟩, (signature.val.absorbed, signature.val.rootColor))))
  refine List.mem_map.mpr ⟨cell, coordinates.complete cell, ?_⟩
  exact Subtype.ext (level_slot_signature_ext rfl rfl rfl rfl rfl)

abbrev LevelSlotSignatureWord (k c : Nat) :=
  {word : Fin c → LevelBoundedSlotSignature k //
    ∀ i, 0 < (word i).val.size ∧
      (word i).val.markCount + (word i).val.childCount + bitValue (word i).val.absorbed ≤ (word i).val.size}

noncomputable def levelSlotSignatureWordListing (k c : Nat) : FiniteListing (LevelSlotSignatureWord k c) :=
  subtypeListing (functionListing (finListing c) (levelBoundedSlotSignatureListing k) (levelBoundedSlotSignatureZero k)) _

def levelSlotSignatureWordList {k c : Nat} (word : LevelSlotSignatureWord k c) : List LevelSlotSignature :=
  List.ofFn (fun i => (word.val i).val)

end ReducibleFlow.Formal

