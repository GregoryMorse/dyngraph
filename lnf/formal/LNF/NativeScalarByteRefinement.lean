module

public import LNF.NativeByteWordBridge

public section

/-! Construct actual byte heaps for existing owned scalar word traces.
The syntactic scalar condition excludes bulk memset/memcpy operations, whose
library byte realization remains separate. Every current read and store is
realized in order, preserving the SAME intermediate aligned word projection. -/

set_option autoImplicit false
namespace LNF

@[expose] def nativeScalarWordEventByte : NativeOwnedMemoryEvent → Option NativeByteMemoryEvent
  | .read buffer index value => some (.read (nativeWordAddress buffer index) 8 value)
  | .write (.store buffer index value) => some (.store (nativeWordAddress buffer index) 8 value)
  | .write (.memset _) | .write (.memcpy _ _) => none

@[expose] def NativeScalarWordTrace (events : List NativeOwnedMemoryEvent) : Prop :=
  ∀ event, event ∈ events → (nativeScalarWordEventByte event).isSome = true

@[expose] def nativeScalarWordTraceBytes (events : List NativeOwnedMemoryEvent) : List NativeByteMemoryEvent :=
  events.filterMap nativeScalarWordEventByte

theorem nativeScalarWordTrace_append (left right : List NativeOwnedMemoryEvent)
    (first : NativeScalarWordTrace left) (second : NativeScalarWordTrace right) : NativeScalarWordTrace (left ++ right) := by
  intro event present
  rcases List.mem_append.mp present with before | after
  · exact first event before
  · exact second event after

theorem nativeScalarWordTraceBytes_length (events : List NativeOwnedMemoryEvent) (scalar : NativeScalarWordTrace events) :
    (nativeScalarWordTraceBytes events).length = events.length := by
  induction events with
  | nil => rfl
  | cons event events ih =>
    have head := scalar event List.mem_cons_self
    have tail : NativeScalarWordTrace events := fun item present => scalar item (List.mem_cons_of_mem event present)
    cases found : nativeScalarWordEventByte event with
    | none => simp [found] at head
    | some byte => simpa [nativeScalarWordTraceBytes, List.filterMap_cons, found] using congrArg (Nat.add 1) (ih tail)

theorem nativeOwnedScalarMemoryStep_byte (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    {event : NativeOwnedMemoryEvent} {wordHeap after : NativeWordHeap}
    (step : NativeOwnedMemoryStep allocations event wordHeap after)
    {byteEvent : NativeByteMemoryEvent} (scalar : nativeScalarWordEventByte event = some byteEvent)
    (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧ NativeOwnedByteStep allocations byteEvent heap afterHeap := by
  subst wordHeap
  cases step with
  | read read =>
    cases scalar
    exact ⟨heap, rfl, .read (nativeOwnedWordRead_byte allocations valid heap _ _ _ read)⟩
  | write write =>
    cases write with
    | store current buffer index value owned inside =>
      cases scalar
      have realized := nativeOwnedWordStore_byte allocations valid heap buffer index value owned inside
      exact ⟨_, realized.2, realized.1⟩
    | memset => cases scalar
    | memcpy => cases scalar

theorem nativeOwnedScalarMemoryRun_byte (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    {events : List NativeOwnedMemoryEvent} {wordHeap after : NativeWordHeap}
    (run : NativeOwnedMemoryRun allocations events wordHeap after) (scalar : NativeScalarWordTrace events)
    (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeOwnedByteRun allocations (nativeScalarWordTraceBytes events) heap afterHeap := by
  induction run generalizing heap with
  | done => exact ⟨heap, matching.symm, .done heap⟩
  | @next event events wordHeap middle after step rest ih =>
    have head := scalar event List.mem_cons_self
    have tail : NativeScalarWordTrace events := fun item present => scalar item (List.mem_cons_of_mem event present)
    cases found : nativeScalarWordEventByte event with
    | none => simp [found] at head
    | some byteEvent =>
      obtain ⟨middleHeap, middleMatching, actualStep⟩ := nativeOwnedScalarMemoryStep_byte allocations valid step found heap matching
      obtain ⟨afterHeap, afterMatching, actualRest⟩ := ih tail middleHeap middleMatching.symm
      refine ⟨afterHeap, afterMatching, ?_⟩
      simpa [nativeScalarWordTraceBytes, List.filterMap_cons, found] using NativeOwnedByteRun.next actualStep actualRest

end LNF
