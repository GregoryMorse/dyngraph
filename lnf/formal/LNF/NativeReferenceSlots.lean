module

public import LNF.NativeByteWordBridge

public section

/-! Initialized owning pointer words with distinct actual addresses. Address
capacity bounds their population; this does not assert that arbitrary C locals,
registers, caches or external owners have already been enumerated. -/

set_option autoImplicit false
namespace LNF

@[expose] def NativeReferenceSlots (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (slots : List (Nat × Nat)) : Prop :=
  (slots.map Prod.fst).Nodup ∧ ∀ slot, slot ∈ slots →
    NativeOwnedWordRead allocations (nativeAlignedByteWordHeap heap) ⟨slot.1, 1⟩ 0 slot.2

theorem nativeReferenceSlots_length_bound (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (slots : List (Nat × Nat)) (represented : NativeReferenceSlots allocations heap slots) :
    slots.length ≤ 2 ^ 61 := by
  have bounds (address : Nat) (present : address ∈ slots.map Prod.fst) : address % 8 = 0 ∧ address + 8 < 2 ^ 64 := by
    obtain ⟨slot, member, same⟩ := List.mem_map.mp present
    have owned := nativeWordOwns_valid allocations valid _ (represented.2 slot member).owned
    change 0 < slot.1 ∧ slot.1 % 8 = 0 ∧ slot.1 + 8 * 1 < 2 ^ 64 at owned
    rw [← same]; exact ⟨owned.2.1, by omega⟩
  have unique : ((slots.map Prod.fst).map (fun address => address / 8)).Nodup := by
    apply List.pairwise_map.mpr
    exact represented.1.imp_of_mem (by
      intro left right leftMember rightMember different same
      have leftAligned := (bounds left leftMember).1
      have rightAligned := (bounds right rightMember).1
      have leftDivision := Nat.mod_add_div left 8
      have rightDivision := Nat.mod_add_div right 8
      exact different (by omega))
  have subset : ((slots.map Prod.fst).map (fun address => address / 8)) ⊆ List.range (2 ^ 61) := by
    intro word member
    obtain ⟨address, present, same⟩ := List.mem_map.mp member
    have bound := (bounds address present).2
    rw [List.mem_range, ← same]
    have powers : 2 ^ 64 = 8 * (2 ^ 61) := by decide
    rw [powers] at bound
    omega
  have length := unique.length_le_of_subset subset
  simpa only [List.length_map, List.length_range] using length

theorem nativeReferenceSlots_count_room (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (slots : List (Nat × Nat)) (represented : NativeReferenceSlots allocations heap slots)
    (pointer count : Nat) (matching : count = (slots.map Prod.snd).count pointer) : count + 2 < 2 ^ 63 := by
  have population := nativeReferenceSlots_length_bound allocations valid heap slots represented
  have multiplicity := List.count_le_length (a := pointer) (l := slots.map Prod.snd)
  rw [List.length_map] at multiplicity
  have arithmetic : 2 ^ 61 + 2 < 2 ^ 63 := by decide
  omega

end LNF
