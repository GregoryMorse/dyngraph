module
public import WordHashInteriorSelector

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorProducer
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)

def produceRaw {width : Nat} (_heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :=
  let selected:=WordHashInteriorSelector.raw frame state
  match selected.2 with
  | none => (selected.1,none)
  | some bits => WordHashInteriorCandidate.raw bits seed selected.1

def produceProfile {width : Nat} (_heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :=
  let selected:=WordHashInteriorSelector.profile frame state
  match selected.1.2 with
  | none => ((selected.1.1,none),selected.2+2)
  | some bits =>
    let candidate:=WordHashInteriorCandidate.profile bits seed selected.1.1
    (candidate.1,selected.2+candidate.2+4)

theorem produce_erasure {width : Nat} (heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :
    produceRaw heap frame seed state=(produceProfile heap frame seed state).1 := by
  simp only [produceRaw,produceProfile,←WordHashInteriorSelector.erasure,←WordHashInteriorCandidate.erasure]
  split <;> rfl

theorem produce_result {width : Nat} (heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :
    (produceRaw heap frame seed state).2=WordHashErasedProducer.produce heap frame seed := by
  simp only [produceRaw,WordHashErasedProducer.produce,WordHashInteriorSelector.result heap]
  split <;> simp_all only [WordHashInteriorCandidate.result]

theorem produce_store {width : Nat} (heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :
    (produceRaw heap frame seed state).1.store=state.store := by
  unfold produceRaw
  dsimp only
  split <;> simp only [WordHashInteriorCandidate.store,WordHashInteriorSelector.store]

theorem produce_words {width : Nat} (heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :
    (produceRaw heap frame seed state).1.words=state.words := by
  unfold produceRaw
  dsimp only
  split <;> simp only [WordHashInteriorCandidate.words,WordHashInteriorSelector.words]

theorem produce_work {width : Nat} (heap : Word width → Word width) (frame : Frame width) (seed : Word width) (state : StackState width) :
    (produceProfile heap frame seed state).2≤128*(WordHashResidentProducer.produce heap frame seed).2 := by
  have hs:=WordHashInteriorSelector.work_comparison heap frame state
  unfold produceProfile WordHashResidentProducer.produce
  dsimp only
  simp only [←WordHashInteriorSelector.erasure,WordHashInteriorSelector.result heap,WordHashErasedProducer.select_erasure]
  split
  · simp_all only []
    omega
  · rename_i bits hbits
    simp_all only []
    have hc:=WordHashInteriorCandidate.work bits seed (WordHashInteriorSelector.raw frame state).1
    have hm : 8≤(WordHashResidentProducer.candidate bits seed).2 := by
      unfold WordHashResidentProducer.candidate
      split <;> dsimp only <;> omega
    omega

end DynamicLexBFS.WordHashInteriorProducer
