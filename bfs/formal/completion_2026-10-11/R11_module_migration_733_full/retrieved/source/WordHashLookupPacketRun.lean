module
public import WordHashLookupPacket

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLookupPacketRun
open WordHashLinkedLookup WordHashLookupMachine

def run {width : Nat} : Nat → Heap → WordHashLookupPacket.Packet width → WordHashLookupPacket.Packet width
  | 0,_,state => state
  | budget+1,heap,state =>
      if (WordHashLookupPacket.decode state).pc=.done then state
      else run budget heap (WordHashLookupPacket.step heap state)

def states {width : Nat} : Nat → Heap → WordHashLookupPacket.Packet width → List (WordHashLookupPacket.Packet width)
  | 0,_,state => [state]
  | budget+1,heap,state =>
      if (WordHashLookupPacket.decode state).pc=.done then [state]
      else state::states budget heap (WordHashLookupPacket.step heap state)

theorem refinement (width budget : Nat) (heap : Heap) (state : WordHashLookupPacket.Packet width)
    (hw : 7<2^width) (hh : HeapFits width heap) :
    WordHashLookupPacket.decode (run budget heap state)=
      WordHashLookupMachine.run budget heap (WordHashLookupPacket.decode state) := by
  induction budget generalizing state with
  | zero => rfl
  | succ budget ih =>
    by_cases hd : (WordHashLookupPacket.decode state).pc=.done
    · simp only [run,WordHashLookupMachine.run,hd,ite_true]
    · simp only [run,WordHashLookupMachine.run,hd,ite_false,ih,WordHashLookupPacket.step_refinement width heap state hw hh]

theorem states_refinement (width budget : Nat) (heap : Heap) (state : WordHashLookupPacket.Packet width)
    (hw : 7<2^width) (hh : HeapFits width heap) :
    (states budget heap state).map WordHashLookupPacket.decode=
      WordHashLookupMachine.states budget heap (WordHashLookupPacket.decode state) := by
  induction budget generalizing state with
  | zero => rfl
  | succ budget ih =>
    by_cases hd : (WordHashLookupPacket.decode state).pc=.done
    · simp only [states,WordHashLookupMachine.states,hd,ite_true,List.map_cons,List.map_nil]
    · simp only [states,WordHashLookupMachine.states,hd,ite_false,List.map_cons,ih,
        WordHashLookupPacket.step_refinement width heap state hw hh]

theorem result (width : Nat) (heap : Heap) (fuel address query : Nat)
    (hw : 7<2^width) (hh : HeapFits width heap) (hs : Fits width (initial fuel address query)) :
    let packet := run (5*fuel+1) heap (WordHashLookupPacket.encode width (initial fuel address query))
    (WordHashLookupPacket.decode packet).answer=WordHashLinkedLookup.exec fuel heap address query ∧
      (WordHashLookupPacket.decode packet).pc=.done := by
  dsimp only
  rw [refinement width _ heap _ hw hh,WordHashLookupPacket.decode_encode width _ hw hs]
  exact WordHashLookupMachine.result heap address query fuel

theorem length_bound (width : Nat) (heap : Heap) (fuel address query : Nat) (records : List WordHashBucketLookup.Entry)
    (hw : 7<2^width) (hh : HeapFits width heap) (hs : Fits width (initial fuel address query))
    (hc : Chain heap address records) (hf : records.length≤fuel) :
    (states (5*fuel+1) heap (WordHashLookupPacket.encode width (initial fuel address query))).length≤
      5*WordHashBucketLookup.examined records query+3 := by
  have h := congrArg List.length
    (states_refinement width (5*fuel+1) heap (WordHashLookupPacket.encode width (initial fuel address query)) hw hh)
  rw [List.length_map,WordHashLookupPacket.decode_encode width _ hw hs] at h
  rw [h]
  exact WordHashLookupMachineMetrics.length_bound heap address records query fuel hc hf

end DynamicLexBFS.WordHashLookupPacketRun
