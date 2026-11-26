import WordHashPortCore
import WordHashCallerStep
set_option autoImplicit false
namespace DynamicLexBFS.WordHashPortStep
open WordHashLookupPacket WordHashFlatControl
open WordHashPortBank (Call)
abbrev Result (width : Nat) := WordHashCallerCore.Outcome width × List (Call width)
def execute {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) : Result width :=
  let saved:=WordHashCallerIR.run WordHashCallerIR.saveCode (WordHashCallerStep.initial limit frame heap scratch raw)
  let made:=WordHashErasedProducer.produce heap saved.active.frame raw
  let prepared:=WordHashErasedPreparation.prepare limit heap saved.active.frame (made.map Prod.snd)
  let normalized:=WordHashCallerIR.run WordHashCallerIR.normalizeCode saved
  let born:=WordHashErasedResidentStep.birthLane normalized.active.frame prepared
  match prepared with
  | none =>
    let restored:=WordHashCallerIR.run WordHashCallerIR.restoreCode normalized
    (⟨restored.active.frame,restored.active.heap,false⟩,[])
  | some next =>
    let installed:=WordHashErasedResidentStep.install next made born
    let out:=WordHashPortCore.execute limit installed heap scratch edit
    let committed:=WordHashCallerIR.run WordHashCallerIR.commitCode (WordHashCallerStep.returned normalized out.1)
    (⟨committed.active.frame,committed.active.heap,out.1.accepted⟩,out.2)
theorem execute_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    (execute limit frame heap scratch edit raw).1=WordHashCallerStep.execute limit frame heap scratch edit raw := by
  simp only [execute,WordHashCallerStep.execute,WordHashCallerStep.result,WordHashPortCore.execute_erasure]
  repeat' first | rfl | (split <;> try simp_all only [])
theorem execute_trace_bound {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    (execute limit frame heap scratch edit raw).2.length≤2*(WordHashABIResidentStep.execute limit frame heap scratch edit raw).hashes := by
  simp only [execute,WordHashABIResidentStep.execute,WordHashCallerIR.save_output,WordHashCallerIR.normalize_output,
    WordHashCallerStep.initial,WordHashCallerSetup.initial,WordHashABICallSetup.initial,
    WordHashErasedProducer.produce_erasure,WordHashErasedPreparation.prepare_erasure,WordHashErasedResidentIR.run_erasure,
    WordHashErasedResidentStep.birth_erasure,WordHashErasedResidentStep.install_erasure]
  split <;> try simp_all only []
  · change 0≤0;omega
  · exact WordHashPortCore.execute_trace_bound limit _ heap scratch edit
end DynamicLexBFS.WordHashPortStep
