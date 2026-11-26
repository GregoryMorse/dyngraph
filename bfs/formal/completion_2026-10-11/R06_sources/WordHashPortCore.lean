import WordHashPortControl
import WordHashCallerCore
set_option autoImplicit false
namespace DynamicLexBFS.WordHashPortCore
open WordHashLookupPacket WordHashFlatControl
open WordHashPortBank (Call)
abbrev Result (width : Nat) := WordHashCallerCore.Outcome width × List (Call width)
def execute {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) : Result width :=
  let current:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame
  if current.tag.val=1 then
    let changed:=match edit with
      | .put key value => WordHashPortControl.scheduledPut limit current (WordHashABIResidentCore.dual current heap) scratch key value
      | .erase key => WordHashPortControl.scheduledErase limit current (WordHashABIResidentCore.dual current heap) scratch key
    let installed:=WordHashCallerCore.dualOutput current changed.1.state
    let retired:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode installed
    (⟨retired,changed.1.state.memory,changed.1.accepted⟩,changed.2)
  else match edit with
    | .put key value =>
      let placed:=WordHashPortControl.put limit current false (WordHashABIResidentCore.single current heap) scratch key value
      match WordHashCallerControl.value placed.1 with
      | none =>
        let bank:=WordHashWordInsert.result placed.1.1
        (⟨WordHashCallerCore.singleOutput current bank,bank.memory,false⟩,placed.2)
      | some bank => (⟨WordHashCallerCore.singleOutput current bank,bank.memory,true⟩,placed.2)
    | .erase key =>
      let removed:=WordHashPortControl.erase limit current false (WordHashABIResidentCore.single current heap) scratch key
      (⟨WordHashCallerCore.singleOutput current removed.1,removed.1.memory,true⟩,removed.2)
theorem execute_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) :
    (execute limit frame heap scratch edit).1=WordHashCallerCore.execute limit frame heap scratch edit := by
  cases edit <;>
    simp only [execute,WordHashCallerCore.execute,WordHashPortControl.scheduled_put_erasure,WordHashPortControl.scheduled_erase_erasure,
      (fun frame destination data key value=>(WordHashPortControl.put_erasure limit frame destination data scratch key value).1),
      (fun frame destination data key=>(WordHashPortControl.erase_erasure limit frame destination data scratch key).1)]
  all_goals repeat' first | rfl | (split <;> try simp_all only [])
theorem execute_trace_bound {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) :
    (execute limit frame heap scratch edit).2.length≤2*(WordHashABIResidentCore.execute limit frame heap scratch edit).hashes := by
  cases edit with
  | put key value =>
    simp only [execute,WordHashABIResidentCore.execute,WordHashErasedResidentIR.run_erasure]
    split
    · exact WordHashPortControl.scheduled_put_trace_bound limit _ _ scratch key value
    · have hp:=WordHashPortControl.put_erasure limit
        (WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).1 false
        (WordHashABIResidentCore.single (WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).1 heap) scratch key value
      have ho:=WordHashCallerControl.put_erasure limit
        (WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).1 false
        (WordHashABIResidentCore.single (WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).1 heap) scratch key value
      simp only [hp.1,ho,WordHashCallerControl.value_projection]
      split <;> try simp_all only []
      all_goals change 1≤2;omega
  | erase key =>
    simp only [execute,WordHashABIResidentCore.execute,WordHashErasedResidentIR.run_erasure]
    split
    · exact WordHashPortControl.scheduled_erase_trace_bound limit _ _ scratch key
    · exact (WordHashPortControl.erase_erasure limit _ false _ scratch key).2
end DynamicLexBFS.WordHashPortCore
