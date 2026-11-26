import WordHashMaterializedTraceStep
import WordHashMaterializedHistory
set_option autoImplicit false
namespace DynamicLexBFS.WordHashMaterializedTraceHistory
open WordHashLookupPacket WordHashFlatControl
open WordHashMaterializedTraceBank (Call)
abbrev Result (width : Nat) := WordHashCallerHistory.Result width × List (Call width)
def run {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) : List (WordHashSeedProducerHistory.Input width) → Result width
  | [] => (⟨frame,heap⟩,[])
  | (edit,raw)::rest =>
    let next:=WordHashMaterializedTraceStep.execute limit frame heap scratch edit raw
    let tail:=run limit next.1.frame next.1.heap scratch rest
    (tail.1,next.2++tail.2)
theorem run_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    (run limit frame heap scratch inputs).1=WordHashMaterializedHistory.run limit frame heap scratch inputs := by
  induction inputs generalizing frame heap with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    simp only [run,WordHashMaterializedHistory.run,WordHashMaterializedTraceStep.execute_erasure,ih]
theorem run_trace_bound {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    (run limit frame heap scratch inputs).2.length≤2*(WordHashABIResidentHistory.run limit frame heap scratch inputs).hashes := by
  induction inputs generalizing frame heap with
  | nil => change 0≤0;omega
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hs:=WordHashMaterializedTraceStep.execute_trace_bound limit frame heap scratch edit raw
    have ht:=ih (WordHashMaterializedTraceStep.execute limit frame heap scratch edit raw).1.frame
      (WordHashMaterializedTraceStep.execute limit frame heap scratch edit raw).1.heap
    simp only [run,WordHashABIResidentHistory.run,List.length_append]
    simp only [WordHashMaterializedTraceStep.execute_erasure,WordHashMaterializedStep.execute_equal,WordHashCallerStep.execute_equal,
      WordHashErasedResidentStep.execute_erasure,WordHashErasedResidentCore.projection] at ht ⊢
    omega
def start {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) : Result width :=
  let initialized:=WordHashFlatCaller.decode (WordHashMaterializedHistory.initialRegisters limit heap initialRaw frame scratch)
  run limit initialized.active.frame initialized.active.heap scratch inputs
theorem start_erasure {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    (start limit heap initialRaw frame scratch inputs).1=WordHashMaterializedHistory.start limit heap initialRaw frame scratch inputs := by
  simp only [start,WordHashMaterializedHistory.start,run_erasure]
theorem start_trace_bound {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    (start limit heap initialRaw frame scratch inputs).2.length≤2*(WordHashABIResidentHistory.start limit heap initialRaw frame scratch inputs).hashes := by
  have h:=run_trace_bound limit
    (WordHashFlatCaller.decode (WordHashMaterializedHistory.initialRegisters limit heap initialRaw frame scratch)).active.frame
    (WordHashFlatCaller.decode (WordHashMaterializedHistory.initialRegisters limit heap initialRaw frame scratch)).active.heap scratch inputs
  simp only [start,WordHashMaterializedHistory.initial_equal,WordHashABIResidentHistory.start,WordHashCallerIR.return_output,WordHashCallerHistory.initialPorts,
    WordHashCallerSetup.initial,WordHashABICallSetup.initial,WordHashErasedHistory.initialize_erasure] at h ⊢
  exact h
theorem initialized_trace_bound {width : Nat} (hw : 0<width) (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    (start limit heap initialRaw frame scratch inputs).2.length≤80*inputs.length := by
  obtain ⟨state,hi,hr⟩:=WordHashABIResidentHistory.initialized_refinement hw limit heap initialRaw frame scratch inputs hl hspace
  obtain ⟨other,hi',_hstate,_hfixed,_hrep,hh,_hcost⟩:=
    WordHashABISemanticHistory.initialized_framed_controller hw limit heap initialRaw scratch inputs hl hspace
  have hs : other=state:=Option.some.inj (hi'.symm.trans hi)
  subst other
  dsimp only at hr hh
  have h:=start_trace_bound limit heap initialRaw frame scratch inputs
  rw [hr.2.2.1] at h
  omega
end DynamicLexBFS.WordHashMaterializedTraceHistory
