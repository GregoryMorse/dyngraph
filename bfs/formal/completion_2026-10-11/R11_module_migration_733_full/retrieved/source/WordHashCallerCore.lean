module
public import WordHashErasedResidentCore
public import WordHashCallerControl
public import WordHashErasedProducer
public import WordHashABIResidentCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCallerCore
open WordHashLookupPacket WordHashFlatControl
abbrev Outcome (width : Nat) := WordHashErasedResidentCore.Outcome width
-- Proof-only adapter, never invoked by runtime execute.
def projection {width : Nat} (out : WordHashABIResidentCore.Outcome width) : Outcome width := ⟨out.frame,out.heap,out.accepted⟩
def singleOutput {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) : Frame width :=
  WordHashErasedResidentIR.run ⟨bank.headCount,bank.liveCount,word width 0,word width 0⟩ (WordHashResidentLifecycle.counterCode false) frame
theorem single_output_erasure {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) :
    singleOutput frame bank=(WordHashABIResidentCore.singleOutput frame bank).1 := by
  simp only [singleOutput,WordHashABIResidentCore.singleOutput,WordHashErasedResidentIR.run_erasure]
def dualOutput {width : Nat} (frame : Frame width) (data : WordHashHeapMigration.State width) : Frame width :=
  WordHashErasedResidentIR.run ⟨data.oldHead,data.oldCount,data.newHead,data.newCount⟩ WordHashABIResidentCore.dualCode frame
theorem dual_output_erasure {width : Nat} (frame : Frame width) (data : WordHashHeapMigration.State width) :
    dualOutput frame data=(WordHashABIResidentCore.dualOutput frame data).1 := by
  simp only [dualOutput,WordHashABIResidentCore.dualOutput,WordHashErasedResidentIR.run_erasure]
def execute {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) : Outcome width :=
  let current:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame
  if current.tag.val=1 then
    let changed:=match edit with
      | .put key value => WordHashCallerControl.scheduledPut limit current (WordHashABIResidentCore.dual current heap) scratch key value
      | .erase key => WordHashCallerControl.scheduledErase limit current (WordHashABIResidentCore.dual current heap) scratch key
    let installed:=dualOutput current changed.state
    let retired:=WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode installed
    ⟨retired,changed.state.memory,changed.accepted⟩
  else match edit with
    | .put key value =>
      let placed:=WordHashCallerControl.put limit current false (WordHashABIResidentCore.single current heap) scratch key value
      match WordHashCallerControl.value placed with
      | none =>
        let bank:=WordHashWordInsert.result placed.1
        ⟨singleOutput current bank,bank.memory,false⟩
      | some bank => ⟨singleOutput current bank,bank.memory,true⟩
    | .erase key =>
      let removed:=WordHashCallerControl.erase limit current false (WordHashABIResidentCore.single current heap) scratch key
      ⟨singleOutput current removed,removed.memory,true⟩
theorem execute_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) :
    execute limit frame heap scratch edit=projection (WordHashABIResidentCore.execute limit frame heap scratch edit) := by
  cases edit <;>
    simp only [execute,WordHashABIResidentCore.execute,WordHashErasedResidentIR.run_erasure,
      WordHashCallerControl.scheduled_put_erasure,WordHashCallerControl.scheduled_erase_erasure,
      WordHashCallerControl.put_erasure,WordHashCallerControl.erase_erasure,WordHashCallerControl.value_projection,
      single_output_erasure,dual_output_erasure,WordHashCallerControl.projection]
  all_goals repeat' first | rfl | (split <;> try simp_all only [projection])
theorem execute_equal {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) :
    execute limit frame heap scratch edit=WordHashErasedResidentCore.execute limit frame heap scratch edit := by
  rw [execute_erasure,WordHashErasedResidentCore.execute_erasure];rfl
end DynamicLexBFS.WordHashCallerCore
