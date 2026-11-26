module
public import WordHashErasedResidentCore
public import WordHashABIResidentStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashErasedResidentStep
open WordHashLookupPacket WordHashFlatControl
def birthLane {width : Nat} (current : Frame width) : Option (Frame width) → Option Bool
  | none => none
  | some prepared =>
    if current.tag.val=1 then none else if prepared.tag.val=1 then some (unflag prepared.destination)
    else if prepared.source.val=current.source.val then none else some (unflag prepared.source)
theorem birth_erasure {width : Nat} (current : Frame width) (prepared : Option (Frame width)) :
    birthLane current prepared=(WordHashABIResidentStep.birthLane current prepared).1 := by
  cases prepared <;> simp only [birthLane,WordHashABIResidentStep.birthLane]
  repeat' first | rfl | split
def install {width : Nat} (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool) : Frame width :=
  match creation with
  | none => frame
  | some lane => match made with
    | none => frame
    | some pair => WordHashErasedResidentIR.run ⟨pair.1.bits,pair.1.salt,word width 0,word width 0⟩
        (WordHashResidentLifecycle.metadataCode lane) frame
theorem install_erasure {width : Nat} (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool) :
    install frame made creation=(WordHashABIResidentStep.install frame made creation).1 := by
  cases creation <;> cases made <;> simp only [install,WordHashABIResidentStep.install,WordHashErasedResidentIR.run_erasure]
def execute {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) : WordHashErasedResidentCore.Outcome width :=
  let made:=WordHashErasedProducer.produce heap frame raw
  let prepared:=WordHashErasedPreparation.prepare limit heap frame (made.map Prod.snd)
  let normalized:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame
  let born:=birthLane normalized prepared
  match prepared with
  | none => ⟨frame,heap,false⟩
  | some next => WordHashErasedResidentCore.execute limit (install next made born) heap scratch edit
theorem execute_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    execute limit frame heap scratch edit raw=WordHashErasedResidentCore.projection (WordHashABIResidentStep.execute limit frame heap scratch edit raw) := by
  simp only [execute,WordHashABIResidentStep.execute,WordHashErasedProducer.produce_erasure,
    WordHashErasedPreparation.prepare_erasure,WordHashErasedResidentIR.run_erasure,birth_erasure,install_erasure,
    WordHashErasedResidentCore.execute_erasure]
  split <;> simp_all only [WordHashErasedResidentCore.projection]
end DynamicLexBFS.WordHashErasedResidentStep
