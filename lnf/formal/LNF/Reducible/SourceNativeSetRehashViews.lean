module

public import LNF.Reducible.SourceNativeSetCleanMemory

public section

/-! Old-table cursors are borrowed suffix views of the SAME live range.
The next suffix is derived by address/index arithmetic, not supplied as a
new table or output certificate. Head pointer/cache observations come from
actual initialized words; a disjoint destination store preserves the source. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def nativeSetOldCursor (base offset : Nat) : Nat := base + 16 * offset

theorem nativeSetOldSuffix_subview (base slots offset length : Nat) (inside : offset + length ≤ slots) :
    NativeWordSubview (nativeSetTableBuffer (nativeSetOldCursor base offset) length) (nativeSetTableBuffer base slots) := by
  refine ⟨2 * offset, ?_, ?_⟩
  · change base + 16 * offset = base + 8 * (2 * offset)
    omega
  · change 2 * offset + 2 * length ≤ 2 * slots
    omega

theorem nativeSetTableWords_tail (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V) (base : Nat)
    (head : PythonSetProbeEntry V) (rest : List (PythonSetProbeEntry V))
    (represented : NativeSetTableWords heap dummy objectValue base (head :: rest)) : NativeSetTableWords heap dummy objectValue (base + 16) rest := by
  intro index inside
  have atNext := represented (index + 1) (by simp only [List.length_cons]; omega)
  have key : nativeSetKeyAddress (base + 16) index = nativeSetKeyAddress base (index + 1) := by unfold nativeSetKeyAddress; omega
  have cache : nativeSetHashAddress (base + 16) index = nativeSetHashAddress base (index + 1) := by unfold nativeSetHashAddress; omega
  unfold nativeSetLoadEntry
  rw [key, cache]
  simpa only [nativeSetLoadEntry, sourceSetProbeArray, List.getElem?_cons_succ] using atNext

theorem nativeSetOldCursor_next (base offset : Nat) : nativeSetOldCursor base (offset + 1) = nativeSetOldCursor base offset + 16 := by
  unfold nativeSetOldCursor
  omega

theorem nativeSetRehash_head_reads (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap)
    (dummy : Nat) (objectValue : Nat → V) (base slots offset : Nat) (head : PythonSetProbeEntry V) (rest : List (PythonSetProbeEntry V))
    (represented : NativeSetTableWords heap dummy objectValue (nativeSetOldCursor base offset) (head :: rest))
    (owned : NativeWordOwns allocations (nativeSetTableBuffer base slots)) (inside : offset + (head :: rest).length ≤ slots) :
    NativeOwnedWordRead allocations heap (nativeSetTableBuffer (nativeSetOldCursor base offset) (head :: rest).length) 0 (nativeSetEntryWords dummy head).1 ∧
    NativeOwnedWordRead allocations heap (nativeSetTableBuffer (nativeSetOldCursor base offset) (head :: rest).length) 1 (nativeSetEntryWords dummy head).2 ∧
    NativeSetEntryValid dummy objectValue head := by
  have suffixOwned := nativeWordOwns_subview allocations _ _ owned (nativeSetOldSuffix_subview base slots offset (head :: rest).length inside)
  have loaded : nativeSetLoadEntry heap dummy objectValue (nativeSetOldCursor base offset) 0 = some head := by
    simpa only [sourceSetProbeArray, List.getElem?_cons_zero, Option.getD_some] using represented 0 (by simp)
  have words := nativeSetLoadEntry_exact_words heap heapValid dummy objectValue _ 0 head loaded
  have valid : NativeSetEntryValid dummy objectValue head := by
    simpa only [sourceSetProbeArray, List.getElem?_cons_zero, Option.getD_some] using
      nativeSetTableWords_entries_valid heap heapValid dummy objectValue _ (head :: rest) represented 0 (by simp)
  exact ⟨⟨suffixOwned, by simp [nativeSetTableBuffer], words.1⟩, ⟨suffixOwned, by simp [nativeSetTableBuffer]; omega, words.2⟩, valid⟩

theorem nativeSetRehash_source_store_frame (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V)
    (source sourceSlots offset destination destinationSlots position : Nat) (todo : List (PythonSetProbeEntry V))
    (represented : NativeSetTableWords heap dummy objectValue (nativeSetOldCursor source offset) todo)
    (sourceInside : offset + todo.length ≤ sourceSlots) (destinationInside : position < destinationSlots)
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer destination destinationSlots) (nativeSetTableBuffer source sourceSlots))
    (entry : PythonSetProbeEntry V) :
    NativeSetTableWords (nativeSetStoreEntry heap dummy destination position entry) dummy objectValue (nativeSetOldCursor source offset) todo := by
  have suffixSeparate := nativeWordSubview_disjoint _ _ _ _ (nativeWordSubview_refl _)
    (nativeSetOldSuffix_subview source sourceSlots offset todo.length sourceInside) separate
  exact nativeSetTableWords_frame heap _ dummy objectValue _ todo represented
    (nativeSetStoreEntry_frame heap dummy destination destinationSlots position entry destinationInside _ suffixSeparate)

end LNF.Reducible
