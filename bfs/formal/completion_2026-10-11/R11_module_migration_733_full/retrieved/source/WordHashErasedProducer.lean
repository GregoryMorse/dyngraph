module
public import WordHashErasedPreparation
public import WordHashResidentProducer

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashErasedProducer
open WordHashLookupPacket WordHashFlatControl WordHashSeedMetadata
open WordHashWordProgram (Context)
def candidate {width : Nat} (bits raw : Word width) : Option (WordHashResidentProducer.Made width) :=
  if 2≤bits.val ∧ bits.val<width then
    let sampled:=word width (raw.val/2)
    let twice:=word width (2*sampled.val)
    some (⟨bits,word width (twice.val+1)⟩,word width ((word width 1).val*2^bits.val))
  else none
theorem candidate_erasure {width : Nat} (bits raw : Word width) :
    candidate bits raw=(WordHashResidentProducer.candidate bits raw).1 := by
  simp only [candidate,WordHashResidentProducer.candidate,WordHashWordResizeTarget.half,WordHashProducerWords.odd,WordHashProducerWords.left]
  split <;> rfl
def select {width : Nat} (heap : Word width → Word width) (frame : Frame width) : Option (Word width) :=
  let current:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame
  if current.tag.val=1 then none else
    let bits:=if unflag current.source then current.secondBits else current.firstBits
    let context : Context width:=⟨bits,current.oldCapacity,word width 0,current.count⟩
    let machine:=WordHashWordErase.entry ⟨heap,current.head,current.count⟩ (word width 0) current.count (word width 0) (word width 0)
    if WordHashErasedWordProgram.test context machine (.equal (.metadata .live) (.metadata .capacity)) then
      some (WordHashErasedWordProgram.evaluate context machine (.add (.metadata .start) (.literal 1)))
    else if WordHashErasedWordProgram.test context machine (.less (.metadata .capacity) (.literal 8)) then none else
      let quarter:=word width (context.capacity.val/4)
      if WordHashErasedWordProgram.test {context with initialized:=quarter} machine (.less (.metadata .initialized) (.metadata .live)) then none
      else some (WordHashErasedWordProgram.evaluate context machine (.subtract (.metadata .start) (.literal 1)))
theorem select_erasure {width : Nat} (heap : Word width → Word width) (frame : Frame width) :
    select heap frame=(WordHashResidentProducer.select heap frame).1 := by
  simp only [select,WordHashResidentProducer.select,WordHashErasedResidentIR.run_erasure,
    WordHashErasedWordProgram.test_erasure,WordHashErasedWordProgram.evaluate_erasure,WordHashMultiplyShift.high]
  repeat' first | rfl | split
def produce {width : Nat} (heap : Word width → Word width) (frame : Frame width) (raw : Word width) : Option (WordHashResidentProducer.Made width) :=
  match select heap frame with
  | none => none
  | some bits => candidate bits raw
theorem produce_erasure {width : Nat} (heap : Word width → Word width) (frame : Frame width) (raw : Word width) :
    produce heap frame raw=(WordHashResidentProducer.produce heap frame raw).1 := by
  simp only [produce,WordHashResidentProducer.produce,select_erasure,candidate_erasure]
  split <;> simp_all only []
end DynamicLexBFS.WordHashErasedProducer
