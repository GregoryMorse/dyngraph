module

public import LNF.NativeGCTrackByte
public import LNF.NativeGCAllocationControl

public section

/-! Current tstate->interp and interp->gc.generation0 pointer expressions.
Conditional pointer8/int4 layout puts interp at tstate+16 and generation0 at
GC state+96. Interpreter GC offset remains explicit ABI layout input. The
atomic current-tstate selection/GIL/debug assertions are not certified here.
The embedded generation head is not substituted for the loaded pointer. -/

set_option autoImplicit false
namespace LNF

@[expose] def nativeThreadInterpreterBuffer (tstate : Nat) : NativeWordBuffer := ⟨tstate + 16, 1⟩

@[expose] def nativeGCGeneration0PointerBuffer (gcState : Nat) : NativeWordBuffer := ⟨gcState + 96, 1⟩

inductive NativeGCTrackContextRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (tstate interpGCOffset : Nat) :
    Nat → Nat → List NativeOwnedMemoryEvent → Prop where
  | resolve (interpreter head : Nat) : NativeOwnedWordRead allocations heap (nativeThreadInterpreterBuffer tstate) 0 interpreter →
      NativeOwnedWordRead allocations heap (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset)) 0 head →
      NativeGCTrackContextRun allocations heap tstate interpGCOffset (interpreter + interpGCOffset) head
        [.read (nativeThreadInterpreterBuffer tstate) 0 interpreter,
          .read (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset)) 0 head]

theorem nativeGCTrackContextRun_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (tstate interpGCOffset interpreter head : Nat)
    (interpreterRead : NativeOwnedWordRead allocations heap (nativeThreadInterpreterBuffer tstate) 0 interpreter)
    (headRead : NativeOwnedWordRead allocations heap (nativeGCGeneration0PointerBuffer (interpreter + interpGCOffset)) 0 head) :
    ∃ gcState events, NativeGCTrackContextRun allocations heap tstate interpGCOffset gcState head events :=
  ⟨_, _, .resolve interpreter head interpreterRead headRead⟩

theorem nativeGCTrackContextRun_byte (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (tstate interpGCOffset gcState head : Nat) {events : List NativeOwnedMemoryEvent}
    (run : NativeGCTrackContextRun allocations (nativeAlignedByteWordHeap heap) tstate interpGCOffset gcState head events) :
    NativeOwnedByteRun allocations (nativeScalarWordTraceBytes events) heap heap ∧ (nativeScalarWordTraceBytes events).length = 2 := by
  cases run with
  | resolve interpreter head interpreterRead headRead =>
    exact ⟨.next (.read (nativeOwnedWordRead_byte allocations valid heap _ _ _ interpreterRead))
      (.next (.read (nativeOwnedWordRead_byte allocations valid heap _ _ _ headRead)) (.done heap)), rfl⟩

theorem nativeGCTrackContextRun_fields (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (tstate interpGCOffset gcState head : Nat) {events : List NativeOwnedMemoryEvent}
    (run : NativeGCTrackContextRun allocations heap tstate interpGCOffset gcState head events) :
    ∃ interpreter, gcState = interpreter + interpGCOffset ∧ heap (tstate + 16) = some interpreter ∧
      heap (gcState + 96) = some head ∧
      (nativeGCControlAddresses gcState (tstate + 88)).count = gcState + 44 ∧
      (nativeGCControlAddresses gcState (tstate + 88)).threshold = gcState + 40 := by
  cases run with
  | resolve interpreter head interpreterRead headRead => exact ⟨interpreter, rfl, interpreterRead.observed, headRead.observed, rfl, rfl⟩

end LNF
