module
public import LevelSlotSignatureSupport

@[expose] public section

/-! Both inverse maps reindex the entire original complete allocation
family by its actual bounded numerical signature word. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

abbrev LevelSignatureAllocationStratum (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (c : Nat) (signatures : Fin c → LevelSlotSignature) :=
  {allocation : LevelColoredSlotArray h marks children ret c //
    ∀ i, LevelSlotSignatureSpec listing marks children (LevelOrdinaryFiller h marks children ret) (signatures i) (allocation.val i)}

noncomputable def levelAllocationSignatureWord (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat)
    (allocation : LevelColoredSlotArray h marks children ret c) : LevelSlotSignatureWord (listing.elements.length - 1) c := by
  let bounded : Fin c → LevelBoundedSlotSignature (listing.elements.length - 1) := fun i =>
    ⟨levelSlotActualSignature listing (allocation.val i), by
      have bounds := level_allocation_signature_bounds listing colors c allocation i
      exact ⟨bounds.2.1, by omega, by omega⟩⟩
  exact ⟨bounded, fun i => ⟨(level_allocation_signature_bounds listing colors c allocation i).1,
    (level_allocation_signature_bounds listing colors c allocation i).2.2⟩⟩

abbrev LevelSignatureAllocations (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V) (c : Nat) :=
  Sigma (fun word : LevelSlotSignatureWord (listing.elements.length - 1) c =>
    LevelSignatureAllocationStratum listing h marks children ret c (fun i => (word.val i).val))

noncomputable def levelAllocationToSignatures (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat)
    (allocation : LevelColoredSlotArray h marks children ret c) :
    LevelSignatureAllocations listing h marks children ret c :=
  ⟨levelAllocationSignatureWord listing colors c allocation,
    ⟨allocation, fun i => level_slot_actual_signature_spec listing colors (allocation.val i)⟩⟩

def levelSignatureToAllocation (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V) (c : Nat)
    (decorated : LevelSignatureAllocations listing h marks children ret c) :
    LevelColoredSlotArray h marks children ret c := decorated.snd.val

theorem level_signature_allocation_signature_word (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat)
    (decorated : LevelSignatureAllocations listing h marks children ret c) :
    levelAllocationSignatureWord listing colors c decorated.snd.val = decorated.fst := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  exact level_slot_signature_spec_unique listing colors marks children (LevelOrdinaryFiller h marks children ret)
    (decorated.fst.val i).val (decorated.snd.val.val i) (decorated.snd.property i)

theorem level_signature_allocation_roundtrip (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat)
    (allocation : LevelColoredSlotArray h marks children ret c) :
    levelSignatureToAllocation listing h marks children ret c (levelAllocationToSignatures listing colors c allocation) = allocation := rfl

theorem level_allocation_signature_roundtrip (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat)
    (decorated : LevelSignatureAllocations listing h marks children ret c) :
    levelAllocationToSignatures listing colors c (levelSignatureToAllocation listing h marks children ret c decorated) = decorated := by
  apply sigma_subtype_components_ext
    (fun (word : LevelSlotSignatureWord (listing.elements.length - 1) c)
      (allocation : LevelColoredSlotArray h marks children ret c) => ∀ i : Fin c,
      LevelSlotSignatureSpec listing marks children (LevelOrdinaryFiller h marks children ret)
      (word.val i).val (allocation.val i))
  · exact level_signature_allocation_signature_word listing colors c decorated
  · rfl

noncomputable def levelAllocationSignatureLabels (listing : FiniteListing V)
    (colors : LevelSlotColorSpec h marks children ret) (c : Nat) :
    LabelIso (LevelColoredSlotArray h marks children ret c) (LevelSignatureAllocations listing h marks children ret c) :=
  ⟨levelAllocationToSignatures listing colors c, levelSignatureToAllocation listing h marks children ret c,
    level_signature_allocation_roundtrip listing colors c, level_allocation_signature_roundtrip listing colors c⟩

end ReducibleFlow.Formal

