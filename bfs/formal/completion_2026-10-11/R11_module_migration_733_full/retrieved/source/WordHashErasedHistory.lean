module
public import WordHashErasedResidentStep
public import WordHashABIResidentHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashErasedHistory
open WordHashLookupPacket WordHashFlatControl
structure Result (width : Nat) where
  frame : Frame width
  heap : Word width → Word width
-- Proof-only adapter; neither run nor start invokes it.
def projection {width : Nat} (out : WordHashABIResidentHistory.Result width) : Result width := ⟨out.frame,out.heap⟩
def run {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) : List (WordHashSeedProducerHistory.Input width) → Result width
  | [] => ⟨frame,heap⟩
  | (edit,raw)::rest =>
    let next:=WordHashErasedResidentStep.execute limit frame heap scratch edit raw
    run limit next.frame next.heap scratch rest
theorem run_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    run limit frame heap scratch inputs=projection (WordHashABIResidentHistory.run limit frame heap scratch inputs) := by
  induction inputs generalizing frame heap with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    simp only [run,WordHashABIResidentHistory.run,WordHashErasedResidentStep.execute_erasure,
      WordHashErasedResidentCore.projection,ih,projection]
def initializeWords {width : Nat} (raw : Word width) (frame : Frame width) : Frame width :=
  let sampled:=word width (raw.val/2)
  let twice:=word width (2*sampled.val)
  let context : WordHashWordProgram.Context width:=⟨word width 2,word width (twice.val+1),word width 0,word width 0⟩
  WordHashErasedResidentIR.run context WordHashResidentLifecycle.initializeCode frame
theorem initialize_erasure {width : Nat} (raw : Word width) (frame : Frame width) :
    initializeWords raw frame=(WordHashABIResidentHistory.initializeWords raw frame).1 := by
  simp only [initializeWords,WordHashABIResidentHistory.initializeWords,WordHashWordResizeTarget.half,
    WordHashProducerWords.odd,WordHashErasedResidentIR.run_erasure]
def start {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) : Result width :=
  run limit (initializeWords initialRaw frame) heap scratch inputs
theorem start_erasure {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    start limit heap initialRaw frame scratch inputs=
      projection (WordHashABIResidentHistory.start limit heap initialRaw frame scratch inputs) := by
  simp only [start,WordHashABIResidentHistory.start,initialize_erasure,run_erasure,projection]
-- This is the separate annotated selected-cost interpretation of the run above.
-- It is not a full runtime theorem or a runtime computation of Nat statistics.
theorem selected_mean {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width)
    (frame : Frame width) (scratch : Packet width) (edits : List (WordHashResizeMode.Edit width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    FiniteRawProduct.total (2^width) (edits.length+1)
      (fun world=>WordHashABIResidentHistory.work limit heap frame scratch edits (world.map (word width)))≤
      (2^width)^(edits.length+1)*(62+3290994*edits.length) :=
  WordHashABIResidentHistory.initialized_mean hw limit heap frame scratch edits hl hspace
end DynamicLexBFS.WordHashErasedHistory
