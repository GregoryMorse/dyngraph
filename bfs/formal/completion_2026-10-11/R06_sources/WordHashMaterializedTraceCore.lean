import WordHashMaterializedTraceControl
import WordHashMaterializedCore
set_option autoImplicit false
namespace DynamicLexBFS.WordHashMaterializedTraceCore
open WordHashLookupPacket WordHashFlatControl
open WordHashMaterializedTraceBank (Call)
abbrev Result (width : Nat) := WordHashMaterializedCore.Outcome width × List (Call width)
def execute {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) : Result width :=
  let current:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame
  if current.tag.val=1 then
    let changed:=match edit with
      | .put key value => WordHashMaterializedTraceControl.scheduledPut limit current (WordHashABIResidentCore.dual current heap) scratch key value
      | .erase key => WordHashMaterializedTraceControl.scheduledErase limit current (WordHashABIResidentCore.dual current heap) scratch key
    let installed:=WordHashMaterializedCore.dualOutput current changed.1.state
    let retired:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode installed
    (⟨retired,changed.1.state.memory,changed.1.accepted⟩,changed.2)
  else match edit with
    | .put key value =>
      let placed:=WordHashMaterializedTraceControl.put limit current false (WordHashABIResidentCore.single current heap) scratch key value
      match WordHashMaterializedControl.value placed.1 with
      | none =>
        let bank:=WordHashWordInsert.result placed.1.1
        (⟨WordHashMaterializedCore.singleOutput current bank,bank.memory,false⟩,placed.2)
      | some bank => (⟨WordHashMaterializedCore.singleOutput current bank,bank.memory,true⟩,placed.2)
    | .erase key =>
      let removed:=WordHashMaterializedTraceControl.erase limit current false (WordHashABIResidentCore.single current heap) scratch key
      (⟨WordHashMaterializedCore.singleOutput current removed.1,removed.1.memory,true⟩,removed.2)
theorem execute_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) :
    (execute limit frame heap scratch edit).1=WordHashMaterializedCore.execute limit frame heap scratch edit := by
  cases edit <;>
    simp only [execute,WordHashMaterializedCore.execute,WordHashMaterializedTraceControl.scheduled_put_erasure,WordHashMaterializedTraceControl.scheduled_erase_erasure,
      (fun frame destination data key value=>(WordHashMaterializedTraceControl.put_erasure limit frame destination data scratch key value).1),
      (fun frame destination data key=>(WordHashMaterializedTraceControl.erase_erasure limit frame destination data scratch key).1)]
  all_goals repeat' first | rfl | (split <;> try simp_all only [])
theorem execute_trace_bound {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) :
    (execute limit frame heap scratch edit).2.length≤2*(WordHashABIResidentCore.execute limit frame heap scratch edit).hashes := by
  cases edit with
  | put key value =>
    simp only [execute,WordHashABIResidentCore.execute,WordHashErasedResidentIR.run_erasure]
    split
    · exact WordHashMaterializedTraceControl.scheduled_put_trace_bound limit _ _ scratch key value
    · have hp:=WordHashMaterializedTraceControl.put_erasure limit
        (WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).1 false
        (WordHashABIResidentCore.single (WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).1 heap) scratch key value
      have ho:=WordHashMaterializedControl.put_erasure limit
        (WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).1 false
        (WordHashABIResidentCore.single (WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).1 heap) scratch key value
      simp only [hp.1,ho,WordHashMaterializedControl.value_projection]
      split <;> try simp_all only []
      all_goals change 1≤2;omega
  | erase key =>
    simp only [execute,WordHashABIResidentCore.execute,WordHashErasedResidentIR.run_erasure]
    split
    · exact WordHashMaterializedTraceControl.scheduled_erase_trace_bound limit _ _ scratch key
    · exact (WordHashMaterializedTraceControl.erase_erasure limit _ false _ scratch key).2
end DynamicLexBFS.WordHashMaterializedTraceCore
