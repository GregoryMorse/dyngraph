module

public import LNF.Reducible.SourceNativeSetIteratorTests
public import LNF.Reducible.SourceNativeSetIteratorGuard
import LNF.Reducible.SourceNativeGraphNextFrame
import LNF.Reducible.SourceGraphPredRowIterator

public section

/-! Literal cursor write, active len decrement/final key read, and exhaustion
detachment. The final key read follows iterator writes and is framed from
the SAME scanned table. Refcount/GC/exception/type/library effects stay open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def nativeSetIteratorYieldHeap (heap : NativeWordHeap) (iterator position lengthHint : Nat) : NativeWordHeap :=
  nativeWordStore (nativeWordStore heap (iterator + 32) position) (iterator + 40) (lengthHint - 1)

@[expose] def nativeSetIteratorExhaustHeap (heap : NativeWordHeap) (iterator position : Nat) : NativeWordHeap :=
  nativeWordStore (nativeWordStore heap (iterator + 32) position) (iterator + 16) 0

inductive NativeSetIteratorAdvanceRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table slots : Nat) :
    Option Nat → Nat → NativeWordHeap → NativeSetIteratorFields → List NativeOwnedMemoryEvent → Prop where
  | exhausted {tests : List NativeOwnedMemoryEvent} {inspected : Nat} :
      NativeSetIteratorKeyTests allocations heap dummy table slots fields.position none tests inspected →
      NativeWordOwns allocations (nativeSetIteratorBuffer iterator) → fields.position + inspected + 1 < 2 ^ 64 →
      NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table slots none inspected
        (nativeSetIteratorExhaustHeap heap iterator (fields.position + inspected + 1))
        { fields with position := fields.position + inspected + 1, setPointer := 0 }
        (tests ++ [.write (.store (nativeSetIteratorBuffer iterator) 4 (fields.position + inspected + 1)),
          .write (.store (nativeSetIteratorBuffer iterator) 2 0)])
  | yielded {pointer terminal inspected : Nat} {tests : List NativeOwnedMemoryEvent} :
      NativeSetIteratorKeyTests allocations heap dummy table slots fields.position (some pointer) tests inspected →
      terminal + 1 = fields.position + inspected →
      NativeWordOwns allocations (nativeSetIteratorBuffer iterator) → fields.position + inspected < 2 ^ 64 →
      0 < fields.lengthHint → fields.lengthHint < 2 ^ 64 →
      NativeOwnedWordRead allocations (nativeWordStore heap (iterator + 32) (fields.position + inspected))
        (nativeSetIteratorBuffer iterator) 5 fields.lengthHint →
      NativeOwnedWordRead allocations (nativeSetIteratorYieldHeap heap iterator (fields.position + inspected) fields.lengthHint)
        (nativeSetTableBuffer table slots) (2 * terminal) pointer →
      NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table slots (some pointer) inspected
        (nativeSetIteratorYieldHeap heap iterator (fields.position + inspected) fields.lengthHint)
        { fields with position := fields.position + inspected, lengthHint := fields.lengthHint - 1 }
        (tests ++ [.write (.store (nativeSetIteratorBuffer iterator) 4 (fields.position + inspected)),
          .read (nativeSetIteratorBuffer iterator) 5 fields.lengthHint,
          .write (.store (nativeSetIteratorBuffer iterator) 5 (fields.lengthHint - 1)),
          .read (nativeSetTableBuffer table slots) (2 * terminal) pointer])

theorem nativeSetIteratorAdvanceRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table slots : Nat) {pointer : Option Nat} {inspected : Nat} {after : NativeWordHeap}
    {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table slots pointer inspected after result events) :
    NativeOwnedMemoryRun allocations events heap after := by
  cases run with
  | exhausted tests owned bounded =>
    exact nativeOwnedMemoryRun_append allocations (nativeSetIteratorKeyTests_memory allocations heap dummy table slots tests)
      (.next (.write (.store heap _ 4 _ owned (by change 4 < 6; decide)))
        (.next (.write (.store _ _ 2 0 owned (by change 2 < 6; decide))) (.done _)))
  | yielded tests terminal owned bounded positive lengthBound lengthRead keyRead =>
    exact nativeOwnedMemoryRun_append allocations (nativeSetIteratorKeyTests_memory allocations heap dummy table slots tests)
      (.next (.write (.store heap _ 4 _ owned (by change 4 < 6; decide))) (.next (.read lengthRead)
        (.next (.write (.store _ _ 5 _ owned (by change 5 < 6; decide))) (.next (.read keyRead) (.done _)))))

theorem nativeSetIteratorAdvanceRun_fields (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table slots : Nat) {pointer : Option Nat} {inspected : Nat} {after : NativeWordHeap}
    {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table slots pointer inspected after result events)
    (represented : NativeSetIteratorWords heap iterator fields) : NativeSetIteratorWords after iterator result := by
  cases run with
  | exhausted tests owned bounded =>
    exact nativeSetIteratorWords_store_set _ iterator _ (nativeSetIteratorWords_store_position heap iterator fields represented _ bounded) 0 (by decide)
  | yielded tests terminal owned bounded positive lengthBound lengthRead keyRead =>
    exact nativeSetIteratorWords_store_length _ iterator _ (nativeSetIteratorWords_store_position heap iterator fields represented _ bounded) _ (by omega)

theorem nativeSetIteratorAdvanceRun_frame (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (iterator : Nat)
    (fields : NativeSetIteratorFields) (dummy table slots : Nat) {pointer : Option Nat} {inspected : Nat} {after : NativeWordHeap}
    {result : NativeSetIteratorFields} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table slots pointer inspected after result events)
    (kept : NativeWordBuffer) (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) kept) (address : Nat) (member : NativeWordMember kept address) :
    after address = heap address := by
  cases run with
  | exhausted =>
    exact (nativeWordStore_frame _ _ kept separate 2 (by change 2 < 6; decide) 0 address member).trans
      (nativeWordStore_frame heap _ kept separate 4 (by change 4 < 6; decide) _ address member)
  | yielded =>
    exact (nativeWordStore_frame _ _ kept separate 5 (by change 5 < 6; decide) _ address member).trans
      (nativeWordStore_frame heap _ kept separate 4 (by change 4 < 6; decide) _ address member)

theorem nativeSetIteratorAdvanceRun_exists (allocations : List NativeWordBuffer) (allocationsValid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (heapValid : NativeWordHeapValid heap) (iterator : Nat) (fields : NativeSetIteratorFields)
    (owned : NativeWordOwns allocations (nativeSetIteratorBuffer iterator)) (represented : NativeSetIteratorWords heap iterator fields)
    (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (table slots : Nat)
    (tableOwned : NativeWordOwns allocations (nativeSetTableBuffer table slots))
    (separate : NativeWordBuffersDisjoint (nativeSetIteratorBuffer iterator) (nativeSetTableBuffer table slots))
    (entries : List (PythonSetProbeEntry V)) (ending : fields.position + entries.length = slots)
    (suffix : NativeSetKeySuffix heap dummy objectValue table fields.position entries)
    (lengthMatch : fields.lengthHint = (pythonSetKeys (entries.map sourceSetProbeSlot)).length) :
    ∃ pointer after result events,
      NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table slots pointer (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected after result events ∧
      pointer.map objectValue = (pythonSetNextScan (entries.map sourceSetProbeSlot)).key ∧ NativeSetIteratorWords after iterator result := by
  have tableValid := nativeWordOwns_valid allocations allocationsValid _ tableOwned
  have tableEnd := tableValid.2.2
  change table + 8 * (2 * slots) < 2 ^ 64 at tableEnd
  have cursorBound : slots + 1 < 2 ^ 64 := by omega
  obtain ⟨reads, loop, remaining⟩ := nativeSetNextKeyLoop_exists allocations heap dummy dummyPositive objectValue table slots fields.position entries tableOwned ending suffix
  obtain ⟨pointer, tests, tested, value⟩ := nativeSetIteratorKeyTests_of_loop allocations heap dummy objectValue table slots loop
  have bounded := nativeSetIteratorKeyTests_bound allocations heap dummy table slots tested (by omega)
  cases answer : pointer with
  | none =>
    rw [answer] at tested value
    have run : NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table slots none (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected
        (nativeSetIteratorExhaustHeap heap iterator (fields.position + (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected + 1))
        { fields with position := fields.position + (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected + 1, setPointer := 0 } _ :=
      .exhausted tested owned (by omega)
    exact ⟨none, _, _, _, run, value, nativeSetIteratorAdvanceRun_fields allocations heap iterator fields dummy table slots run represented⟩
  | some pointer =>
    rw [answer] at tested value
    obtain ⟨terminal, terminalEq, keyRead⟩ := nativeSetIteratorKeyTests_return_read allocations heap dummy table slots tested
    have found : (pythonSetNextScan (entries.map sourceSetProbeSlot)).key = some (objectValue pointer) := value.symm
    have keys := sourceGraphSetNext_keys (entries.map sourceSetProbeSlot) (objectValue pointer) found
    have positive : 0 < fields.lengthHint := by rw [lengthMatch, keys]; simp
    have lengthBound := heapValid _ fields.lengthHint represented.2.2.2
    have positionWords := nativeSetIteratorWords_store_position heap iterator fields represented
      (fields.position + (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected) (by omega)
    have lengthRead : NativeOwnedWordRead allocations (nativeWordStore heap (iterator + 32) (fields.position + (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected))
        (nativeSetIteratorBuffer iterator) 5 fields.lengthHint := ⟨owned, by change 5 < 6; decide, positionWords.2.2.2⟩
    have returned : NativeOwnedWordRead allocations (nativeSetIteratorYieldHeap heap iterator (fields.position + (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected) fields.lengthHint)
        (nativeSetTableBuffer table slots) (2 * terminal) pointer := by
      refine ⟨keyRead.owned, keyRead.inside, ?_⟩
      have member := nativeWordAddress_member (nativeSetTableBuffer table slots) (2 * terminal) keyRead.inside
      exact (nativeWordStore_frame _ _ _ separate 5 (by change 5 < 6; decide) _ _ member).trans
        ((nativeWordStore_frame heap _ _ separate 4 (by change 4 < 6; decide) _ _ member).trans keyRead.observed)
    have run : NativeSetIteratorAdvanceRun allocations heap iterator fields dummy table slots (some pointer) (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected
        (nativeSetIteratorYieldHeap heap iterator (fields.position + (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected) fields.lengthHint)
        { fields with position := fields.position + (pythonSetNextScan (entries.map sourceSetProbeSlot)).inspected, lengthHint := fields.lengthHint - 1 } _ :=
      .yielded tested terminalEq owned (by omega) positive lengthBound lengthRead returned
    exact ⟨some pointer, _, _, _, run, value, nativeSetIteratorAdvanceRun_fields allocations heap iterator fields dummy table slots run represented⟩

end LNF.Reducible
