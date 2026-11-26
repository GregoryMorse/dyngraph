module

public import LNF.Reducible.SourceNativeSetRehashMemory

public section

/-! Literal resize staging before rehash: clear new table, write mask/table,
read fill/used, and only on the dummy-purge branch store fill=used. Used is
never reset. Header counters intentionally differ from the blank/partial
array until the rebuild ends. Allocator/free and installed ABI are separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u

@[expose] def nativeSetResizeHeaderStart (heap : NativeWordHeap) (object destination slots : Nat) : NativeWordHeap :=
  let cleared := nativeWordMemset heap (nativeSetTableBuffer destination slots)
  let mask := nativeWordStore cleared (object + 32) (slots - 1)
  nativeWordStore mask (object + 40) destination

@[expose] def nativeSetResizeStage (heap : NativeWordHeap) (object destination slots : Nat) : NativeWordHeap :=
  let started := nativeSetResizeHeaderStart heap object destination slots
  if (started (object + 16)).getD 0 = (started (object + 24)).getD 0 then started
  else nativeWordStore started (object + 16) ((started (object + 24)).getD 0)

@[expose] def NativeSetResizeFields (heap : NativeWordHeap) (object destination slots used : Nat) : Prop :=
  heap (object + 16) = some used ∧ heap (object + 24) = some used ∧ heap (object + 32) = some (slots - 1) ∧ heap (object + 40) = some destination

theorem nativeSetResizeHeaderStart_other (heap : NativeWordHeap) (object destination slots field : Nat)
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer destination slots) (nativeSetHeaderBuffer object))
    (inside : field < 8) (notMask : field ≠ 4) (notTable : field ≠ 5) :
    nativeSetResizeHeaderStart heap object destination slots (object + 8 * field) = heap (object + 8 * field) := by
  unfold nativeSetResizeHeaderStart
  rw [nativeWordStore_other _ _ _ _ (by omega), nativeWordStore_other _ _ _ _ (by omega)]
  exact nativeWordMemset_frame heap _ _ separate _ (nativeWordAddress_member _ field inside)

theorem nativeSetResizeHeaderStart_mask_table (heap : NativeWordHeap) (object destination slots : Nat)
    (valid : NativeWordBufferValid (nativeSetTableBuffer destination slots)) :
    nativeSetResizeHeaderStart heap object destination slots (object + 32) = some (slots - 1) ∧
    nativeSetResizeHeaderStart heap object destination slots (object + 40) = some destination := by
  have endBound := valid.2.2
  change destination + 8 * (2 * slots) < 2 ^ 64 at endBound
  have pointerBound : destination < 2 ^ 64 := by omega
  have maskBound : slots - 1 < 2 ^ 64 := by omega
  simp [nativeSetResizeHeaderStart, nativeWordStore, Nat.mod_eq_of_lt pointerBound, Nat.mod_eq_of_lt maskBound]

theorem nativeSetResizeStage_fields (heap : NativeWordHeap) (object destination slots filled used : Nat)
    (filledField : heap (object + 16) = some filled) (usedField : heap (object + 24) = some used) (usedBound : used < 2 ^ 64)
    (valid : NativeWordBufferValid (nativeSetTableBuffer destination slots))
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer destination slots) (nativeSetHeaderBuffer object)) :
    NativeSetResizeFields (nativeSetResizeStage heap object destination slots) object destination slots used := by
  have fillBefore : nativeSetResizeHeaderStart heap object destination slots (object + 16) = some filled :=
    (nativeSetResizeHeaderStart_other heap object destination slots 2 separate (by decide) (by decide) (by decide)).trans filledField
  have usedBefore : nativeSetResizeHeaderStart heap object destination slots (object + 24) = some used :=
    (nativeSetResizeHeaderStart_other heap object destination slots 3 separate (by decide) (by decide) (by decide)).trans usedField
  have maskTable := nativeSetResizeHeaderStart_mask_table heap object destination slots valid
  unfold NativeSetResizeFields nativeSetResizeStage
  rw [fillBefore, usedBefore]
  by_cases equal : filled = used
  · simp only [Option.getD_some, equal, ite_true, fillBefore, usedBefore, equal, maskTable.1, maskTable.2, and_self]
  · simp [Option.getD_some, equal, nativeWordStore, usedBefore, maskTable.1, maskTable.2, Nat.mod_eq_of_lt usedBound]

theorem nativeSetResizeStage_table_frame (heap : NativeWordHeap) (object destination slots : Nat)
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer destination slots) (nativeSetHeaderBuffer object))
    (address : Nat) (member : NativeWordMember (nativeSetTableBuffer destination slots) address) :
    nativeSetResizeStage heap object destination slots address = nativeWordMemset heap (nativeSetTableBuffer destination slots) address := by
  have maskFrame := nativeWordStore_frame (nativeWordMemset heap (nativeSetTableBuffer destination slots)) (nativeSetHeaderBuffer object)
    (nativeSetTableBuffer destination slots) separate.symm 4 (by change 4 < 8; decide) (slots - 1) address member
  have tableFrame := nativeWordStore_frame (nativeWordStore (nativeWordMemset heap (nativeSetTableBuffer destination slots)) (object + 32) (slots - 1))
    (nativeSetHeaderBuffer object) (nativeSetTableBuffer destination slots) separate.symm 5 (by change 5 < 8; decide) destination address member
  unfold nativeSetResizeStage
  split
  · exact tableFrame.trans maskFrame
  · rw [show object + 16 = nativeWordAddress (nativeSetHeaderBuffer object) 2 from rfl,
      nativeWordStore_frame _ _ _ separate.symm 2 (by change 2 < 8; decide) _ address member]
    exact tableFrame.trans maskFrame

theorem nativeSetResizeStage_blank (heap : NativeWordHeap) (dummy : Nat) {V : Type u} (objectValue : Nat → V) (object destination slots : Nat)
    (separate : NativeWordBuffersDisjoint (nativeSetTableBuffer destination slots) (nativeSetHeaderBuffer object)) :
    NativeSetTableWords (nativeSetResizeStage heap object destination slots) dummy objectValue destination (List.replicate slots .empty) := by
  apply nativeSetTableWords_frame (nativeWordMemset heap (nativeSetTableBuffer destination slots)) _ dummy objectValue destination (List.replicate slots .empty)
    (nativeSetTableWords_memset heap dummy objectValue destination slots)
  intro address member
  exact nativeSetResizeStage_table_frame heap object destination slots separate address (by simpa only [List.length_replicate] using member)

theorem nativeSetResizeStage_frame (heap : NativeWordHeap) (object destination slots : Nat) (kept : NativeWordBuffer)
    (tableSeparate : NativeWordBuffersDisjoint (nativeSetTableBuffer destination slots) kept)
    (headerSeparate : NativeWordBuffersDisjoint (nativeSetHeaderBuffer object) kept) (address : Nat) (member : NativeWordMember kept address) :
    nativeSetResizeStage heap object destination slots address = heap address := by
  have startedFrame : nativeSetResizeHeaderStart heap object destination slots address = heap address := by
    unfold nativeSetResizeHeaderStart
    rw [show object + 40 = nativeWordAddress (nativeSetHeaderBuffer object) 5 from rfl,
      nativeWordStore_frame _ _ _ headerSeparate 5 (by change 5 < 8; decide) _ address member,
      show object + 32 = nativeWordAddress (nativeSetHeaderBuffer object) 4 from rfl,
      nativeWordStore_frame _ _ _ headerSeparate 4 (by change 4 < 8; decide) _ address member,
      nativeWordMemset_frame heap _ _ tableSeparate address member]
  unfold nativeSetResizeStage
  split
  · exact startedFrame
  · rw [show object + 16 = nativeWordAddress (nativeSetHeaderBuffer object) 2 from rfl,
      nativeWordStore_frame _ _ _ headerSeparate 2 (by change 2 < 8; decide) _ address member]
    exact startedFrame

@[expose] def nativeSetResizeStage_events (heap : NativeWordHeap) (object destination slots : Nat) : List NativeOwnedMemoryEvent :=
  let started := nativeSetResizeHeaderStart heap object destination slots
  let filled := (started (object + 16)).getD 0
  let used := (started (object + 24)).getD 0
  [.write (.memset (nativeSetTableBuffer destination slots)), .write (.store (nativeSetHeaderBuffer object) 4 (slots - 1)),
    .write (.store (nativeSetHeaderBuffer object) 5 destination), .read (nativeSetHeaderBuffer object) 2 filled,
    .read (nativeSetHeaderBuffer object) 3 used] ++ if filled = used then [] else [.write (.store (nativeSetHeaderBuffer object) 2 used)]

theorem nativeSetResizeStage_owned (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object destination slots filled used : Nat)
    (filledField : heap (object + 16) = some filled) (usedField : heap (object + 24) = some used)
    (storage : NativeSetStorage allocations object destination slots) :
    NativeOwnedMemoryRun allocations (nativeSetResizeStage_events heap object destination slots) heap (nativeSetResizeStage heap object destination slots) := by
  have headerOwned := nativeWordOwns_subview allocations _ _ storage.1 (nativeSetHeader_subview object)
  have fillBefore : nativeSetResizeHeaderStart heap object destination slots (object + 16) = some filled :=
    (nativeSetResizeHeaderStart_other heap object destination slots 2 storage.2.2 (by decide) (by decide) (by decide)).trans filledField
  have usedBefore : nativeSetResizeHeaderStart heap object destination slots (object + 24) = some used :=
    (nativeSetResizeHeaderStart_other heap object destination slots 3 storage.2.2 (by decide) (by decide) (by decide)).trans usedField
  have fillRead := nativeSetInitialized_getD _ _ filled fillBefore
  have usedRead := nativeSetInitialized_getD _ _ used usedBefore
  unfold nativeSetResizeStage_events nativeSetResizeStage
  by_cases equal : (nativeSetResizeHeaderStart heap object destination slots (object + 16)).getD 0 =
      (nativeSetResizeHeaderStart heap object destination slots (object + 24)).getD 0
  · simp only [equal, ite_true, List.append_nil]
    rw [equal] at fillRead
    unfold nativeSetResizeHeaderStart at fillRead usedRead ⊢
    refine .next (.write (.memset _ _ storage.2.1)) ?_
    refine .next (.write (.store _ _ 4 _ headerOwned (by change 4 < 8; decide))) ?_
    refine .next (.write (.store _ _ 5 _ headerOwned (by change 5 < 8; decide))) ?_
    exact .next (.read ⟨headerOwned, by change 2 < 8; decide, fillRead⟩) (.next (.read ⟨headerOwned, by change 3 < 8; decide, usedRead⟩) (.done _))
  · simp only [equal, ite_false, List.cons_append, List.nil_append]
    unfold nativeSetResizeHeaderStart at fillRead usedRead ⊢
    refine .next (.write (.memset _ _ storage.2.1)) ?_
    refine .next (.write (.store _ _ 4 _ headerOwned (by change 4 < 8; decide))) ?_
    refine .next (.write (.store _ _ 5 _ headerOwned (by change 5 < 8; decide))) ?_
    refine .next (.read ⟨headerOwned, by change 2 < 8; decide, fillRead⟩) ?_
    refine .next (.read ⟨headerOwned, by change 3 < 8; decide, usedRead⟩) ?_
    exact .next (.write (.store _ _ 2 _ headerOwned (by change 2 < 8; decide))) (.done _)

end LNF.Reducible
