module

public import LNF.Reducible.SourceNativeIntegerNextHashedExisting
import LNF.Reducible.SourceSetStoredHistory

public section

/-! Actual ordered hash/query/probe/DECREF packets and matching stored source
calls repeat on the SAME restored heap/state. This restricted call history is
constructed for any finite count; arbitrary registered-query/caller histories
and interpreter method/return/control costs remain separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

inductive NativeIntegerExistingRepeatRun (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (count longHashSymbol : Nat) (malloc : Nat → Option Nat) (state : SourceSetStoredState Int) :
    Nat → List NativeAtomicByteEvent → List SourceSetCallCost → Prop where
  | done : NativeIntegerExistingRepeatRun allocations heap p count longHashSymbol malloc state 0 [] []
  | next {n index rounds comparisons : Nat} {positions : List Nat}
      {hashEvents suffix : List NativeByteMemoryEvent} {events tailEvents : List NativeAtomicByteEvent} {costs : List SourceSetCallCost} :
      NativeIntegerHashProviderRun allocations heap p longHashSymbol p.hash hashEvents →
      NativeOwnedByteRun allocations hashEvents heap heap →
      NativeIntegerAddQueryProbeRun allocations heap p state.array.entries count (index, true) positions rounds comparisons events →
      NativeByteCountRun allocations (nativeIntegerAddHeldHeap heap p count) p.queryPointer 8 false (count + 1) heap suffix →
      NativeAtomicByteRun allocations heap (hashEvents.map nativeAtomicScalarEvent ++ (events ++ suffix.map nativeAtomicScalarEvent)) allocations heap →
      SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state (some .addExisting) state
        ⟨positions, rounds, comparisons, 0, 0, 0⟩ →
      NativeIntegerExistingRepeatRun allocations heap p count longHashSymbol malloc state n tailEvents costs →
      NativeIntegerExistingRepeatRun allocations heap p count longHashSymbol malloc state (n + 1)
        ((hashEvents.map nativeAtomicScalarEvent ++ (events ++ suffix.map nativeAtomicScalarEvent)) ++ tailEvents)
        (⟨positions, rounds, comparisons, 0, 0, 0⟩ :: costs)

theorem nativeIntegerExistingRepeatRun_atomic (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (count longHashSymbol : Nat) (malloc : Nat → Option Nat) (state : SourceSetStoredState Int)
    {n : Nat} {events : List NativeAtomicByteEvent} {costs : List SourceSetCallCost}
    (run : NativeIntegerExistingRepeatRun allocations heap p count longHashSymbol malloc state n events costs) :
    NativeAtomicByteRun allocations heap events allocations heap := by
  induction run with
  | done => exact .done allocations heap
  | next hash hashPacket probe release packet source rest ih => exact nativeAtomicByteRun_append packet ih

theorem nativeIntegerExistingRepeatRun_source (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (count longHashSymbol : Nat) (malloc : Nat → Option Nat) (state : SourceSetStoredState Int)
    {n : Nat} {events : List NativeAtomicByteEvent} {costs : List SourceSetCallCost}
    (run : NativeIntegerExistingRepeatRun allocations heap p count longHashSymbol malloc state n events costs) :
    SourceSetStoredCallsRun 16 pythonLongHash nativeSetHashWord64
      (List.replicate n ⟨true, nativeLongDecodedValue heap p.queryPointer, p.queryPointer, malloc⟩) state
      (List.replicate n .addExisting) (.finished state) costs := by
  induction run with
  | done => exact .done state
  | next hash hashPacket probe release packet source rest ih =>
    simpa only [List.replicate_succ] using SourceSetStoredCallsRun.next source ih

theorem nativeIntegerExistingRepeatRun_repeat (allocations : List NativeWordBuffer) (heap : NativeByteHeap)
    (p : NativeIntegerProbeParameters) (count longHashSymbol : Nat) (malloc : Nat → Option Nat) (state : SourceSetStoredState Int)
    (index rounds comparisons : Nat) (positions : List Nat) (hashEvents suffix : List NativeByteMemoryEvent) (events : List NativeAtomicByteEvent)
    (hash : NativeIntegerHashProviderRun allocations heap p longHashSymbol p.hash hashEvents)
    (hashPacket : NativeOwnedByteRun allocations hashEvents heap heap)
    (probe : NativeIntegerAddQueryProbeRun allocations heap p state.array.entries count (index, true) positions rounds comparisons events)
    (release : NativeByteCountRun allocations (nativeIntegerAddHeldHeap heap p count) p.queryPointer 8 false (count + 1) heap suffix)
    (packet : NativeAtomicByteRun allocations heap (hashEvents.map nativeAtomicScalarEvent ++ (events ++ suffix.map nativeAtomicScalarEvent)) allocations heap)
    (source : SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc (nativeLongDecodedValue heap p.queryPointer) p.queryPointer true state (some .addExisting) state
      ⟨positions, rounds, comparisons, 0, 0, 0⟩) (n : Nat) :
    NativeIntegerExistingRepeatRun allocations heap p count longHashSymbol malloc state n
      ((List.replicate n (hashEvents.map nativeAtomicScalarEvent ++ (events ++ suffix.map nativeAtomicScalarEvent))).flatten)
      (List.replicate n ⟨positions, rounds, comparisons, 0, 0, 0⟩) := by
  induction n with
  | zero => exact .done
  | succ n ih =>
    simpa only [List.replicate_succ, List.flatten_cons] using NativeIntegerExistingRepeatRun.next hash hashPacket probe release packet source ih

theorem nativeIntegerRepeatedPacket_length (packet : List NativeAtomicByteEvent) (n : Nat) :
    ((List.replicate n packet).flatten).length = n * packet.length := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]; omega

end LNF.Reducible
