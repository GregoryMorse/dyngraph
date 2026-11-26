module

public import LNF.NativeReferenceSlots
public import LNF.Reducible.SourceSetOwnedIdentities

public section

/-! The actual initialized key words construct owning reference slots.
Their target list retains multiplicity and matches the source active-pointer
list. Slot addresses come from the literal table stride, not an output budget. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def nativeSetReferenceSlots (table : Nat) (entries : List (PythonSetProbeEntry V)) : List (Nat × Nat) :=
  entries.zipIdx.filterMap (fun indexed => match indexed.1 with
    | .active _ pointer _ => some (nativeSetKeyAddress table indexed.2, pointer)
    | _ => none)

theorem nativeSetReferenceSlots_targets (table : Nat) (entries : List (PythonSetProbeEntry V)) :
    (nativeSetReferenceSlots table entries).map Prod.snd = sourceSetOwnedIdentities entries := by
  have projection := List.zipIdx_map_fst 0 entries
  calc
    (nativeSetReferenceSlots table entries).map Prod.snd =
        entries.zipIdx.filterMap (fun indexed => match indexed.1 with | .active _ pointer _ => some pointer | _ => none) := by
      simp only [nativeSetReferenceSlots, List.map_filterMap]
      congr 1; funext indexed; cases indexed.1 <;> rfl
    _ = sourceSetOwnedIdentities (entries.zipIdx.map Prod.fst) := by
      simp only [sourceSetOwnedIdentities, List.filterMap_map, Function.comp_def]
      rfl
    _ = sourceSetOwnedIdentities entries := congrArg sourceSetOwnedIdentities projection

theorem nativeSetReferenceSlots_member (table : Nat) (entries : List (PythonSetProbeEntry V)) (slot : Nat × Nat)
    (member : slot ∈ nativeSetReferenceSlots table entries) :
    ∃ index value cached, index < entries.length ∧ sourceSetProbeArray entries index = .active value slot.2 cached ∧
      slot.1 = nativeSetKeyAddress table index := by
  obtain ⟨indexed, present, chosen⟩ := List.mem_filterMap.mp member
  have observed := List.mem_zipIdx_iff_getElem?.mp present
  have inside := (List.getElem?_eq_some_iff.mp observed).1
  have activeView : sourceSetProbeArray entries indexed.2 = indexed.1 := by
    simp only [sourceSetProbeArray, observed, Option.getD_some]
  cases entry : indexed.1 with
  | empty => simp only [entry] at chosen; cases chosen
  | dummy => simp only [entry] at chosen; cases chosen
  | active value pointer cached =>
    simp only [entry] at chosen
    cases chosen
    exact ⟨indexed.2, value, cached, inside, activeView.trans entry, rfl⟩

theorem nativeSetReferenceSlots_subviews (table : Nat) (entries : List (PythonSetProbeEntry V)) (slot : Nat × Nat)
    (member : slot ∈ nativeSetReferenceSlots table entries) : NativeWordSubview ⟨slot.1, 1⟩ (nativeSetTableBuffer table entries.length) := by
  obtain ⟨index, value, cached, inside, active, address⟩ := nativeSetReferenceSlots_member table entries slot member
  exact ⟨2 * index, by change slot.1 = table + 8 * (2 * index); rw [address]; unfold nativeSetKeyAddress; omega,
    by change 2 * index + 1 ≤ 2 * entries.length; omega⟩

theorem nativeSetReferenceSlots_fields (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap)
    (dummy table : Nat) (objectValue : Nat → V) (entries : List (PythonSetProbeEntry V))
    (represented : NativeSetTableWords (nativeAlignedByteWordHeap heap) dummy objectValue table entries)
    (owned : NativeWordOwns allocations (nativeSetTableBuffer table entries.length)) :
    NativeReferenceSlots allocations heap (nativeSetReferenceSlots table entries) := by
  have indexUnique : (entries.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]; exact List.nodup_range'
  have pairwise : entries.zipIdx.Pairwise (fun left right => left.2 ≠ right.2) := List.pairwise_map.mp indexUnique
  refine ⟨?_, ?_⟩
  · rw [nativeSetReferenceSlots, List.map_filterMap]
    apply List.pairwise_filterMap.mpr
    apply pairwise.imp
    intro left right different leftAddress leftChosen rightAddress rightChosen
    cases leftEntry : left.1 <;> cases rightEntry : right.1 <;>
      simp only [leftEntry, rightEntry, Option.map_some, Option.map_none, Option.some.injEq] at leftChosen rightChosen
    all_goals try cases leftChosen
    all_goals try cases rightChosen
    change nativeSetKeyAddress table left.2 ≠ nativeSetKeyAddress table right.2
    unfold nativeSetKeyAddress; omega
  · intro slot member
    obtain ⟨index, value, cached, inside, active, address⟩ := nativeSetReferenceSlots_member table entries slot member
    have loaded := represented index inside
    rw [active] at loaded
    have words := nativeSetLoadEntry_exact_words (nativeAlignedByteWordHeap heap) (nativeAlignedByteWordHeap_valid heap heapValid)
      dummy objectValue table index (.active value slot.2 cached) loaded
    exact ⟨nativeWordOwns_subview allocations _ _ owned (nativeSetReferenceSlots_subviews table entries slot member),
      by change 0 < 1; decide,
      by simpa only [nativeWordAddress, Nat.mul_zero, Nat.add_zero, address, nativeSetEntryWords] using words.1⟩

end LNF.Reducible
