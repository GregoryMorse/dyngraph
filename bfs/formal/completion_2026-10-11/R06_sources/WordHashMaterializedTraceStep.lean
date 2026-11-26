import WordHashMaterializedTraceCore
import WordHashMaterializedStep
set_option autoImplicit false
namespace DynamicLexBFS.WordHashMaterializedTraceStep
open WordHashLookupPacket WordHashFlatControl
open WordHashMaterializedTraceBank (Call)
abbrev Result (width : Nat) := WordHashMaterializedCore.Outcome width × List (Call width)

def execute {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) : Result width :=
  let incoming:=WordHashMaterializedSetup.registers limit frame heap scratch (word width 0) raw (word width 0)
  let saved:=WordHashFlatCaller.run WordHashCallerIR.saveCode incoming
  let made:=WordHashErasedProducer.produce heap (WordHashFlatCaller.decode saved).active.frame raw
  let prepared:=WordHashErasedPreparation.prepare limit heap (WordHashFlatCaller.decode saved).active.frame (made.map Prod.snd)
  let normalized:=WordHashFlatCaller.run WordHashCallerIR.normalizeCode saved
  let born:=WordHashErasedResidentStep.birthLane (WordHashFlatCaller.decode normalized).active.frame prepared
  match prepared with
  | none =>
    let restored:=WordHashFlatCaller.decode (WordHashFlatCaller.run WordHashCallerIR.restoreCode normalized)
    (⟨restored.active.frame,restored.active.heap,false⟩,[])
  | some next =>
    let installed:=WordHashErasedResidentStep.install next made born
    let out:=WordHashMaterializedTraceCore.execute limit installed heap scratch edit
    let outputs:=WordHashMaterializedStep.outputRegisters limit scratch raw normalized out.1
    let committed:=WordHashFlatCaller.decode (WordHashFlatCaller.run WordHashCallerIR.commitCode outputs)
    (⟨committed.active.frame,committed.active.heap,out.1.accepted⟩,out.2)

theorem execute_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    (execute limit frame heap scratch edit raw).1=WordHashMaterializedStep.execute limit frame heap scratch edit raw := by
  simp only [execute,WordHashMaterializedStep.execute,WordHashMaterializedStep.result,WordHashMaterializedTraceCore.execute_erasure]
  repeat' first | rfl | (split <;> try simp_all only [])

theorem execute_trace_bound {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    (execute limit frame heap scratch edit raw).2.length≤2*(WordHashABIResidentStep.execute limit frame heap scratch edit raw).hashes := by
  simp only [execute,WordHashFlatCaller.run_refinement,WordHashMaterializedSetup.registers,WordHashCallerIngress.initialized,
    WordHashMaterializedSetup.source,WordHashABIResidentStep.execute,WordHashCallerIR.save_output,WordHashCallerIR.normalize_output,
    WordHashCallerSetup.initial,WordHashABICallSetup.initial,
    WordHashErasedProducer.produce_erasure,WordHashErasedPreparation.prepare_erasure,WordHashErasedResidentIR.run_erasure,
    WordHashErasedResidentStep.birth_erasure,WordHashErasedResidentStep.install_erasure]
  split <;> try simp_all only []
  · change 0≤0;omega
  · exact WordHashMaterializedTraceCore.execute_trace_bound limit _ heap scratch edit
end DynamicLexBFS.WordHashMaterializedTraceStep
