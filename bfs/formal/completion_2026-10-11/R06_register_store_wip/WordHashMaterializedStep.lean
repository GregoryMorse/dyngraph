import WordHashMaterializedCore
import WordHashCallerStep
set_option autoImplicit false
namespace DynamicLexBFS.WordHashMaterializedStep
open WordHashLookupPacket WordHashFlatControl
open WordHashFlatCaller (Store)
def outputSource {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (out : WordHashErasedResidentCore.Outcome width) : WordHashCallerIngress.Input width :=
  WordHashMaterializedSetup.source limit out.frame out.heap scratch (word width 0) raw (word width 0)
def outputRegisters {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (state : Store width) (out : WordHashErasedResidentCore.Outcome width) : Store width :=
  WordHashCallerIngress.run (outputSource limit scratch raw out) WordHashCallerIngress.returnProgram {state with heap:=out.heap}
theorem output_view {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (state : Store width) (out : WordHashErasedResidentCore.Outcome width) :
    WordHashFlatCaller.decode (outputRegisters limit scratch raw state out)=WordHashCallerStep.returned (WordHashFlatCaller.decode state) out := by
  simp only [outputRegisters,WordHashCallerIngress.return_output,outputSource,WordHashMaterializedSetup.source,
    WordHashCallerStep.returned,WordHashFlatCaller.decode,WordHashCallerLayout.decode]
def result {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) : WordHashCallerStep.Result width :=
  let incoming:=WordHashMaterializedSetup.registers limit frame heap scratch (word width 0) raw (word width 0)
  let saved:=WordHashFlatCaller.run WordHashCallerIR.saveCode incoming
  let made:=WordHashErasedProducer.produce heap (WordHashFlatCaller.decode saved).active.frame raw
  let prepared:=WordHashErasedPreparation.prepare limit heap (WordHashFlatCaller.decode saved).active.frame (made.map Prod.snd)
  let normalized:=WordHashFlatCaller.run WordHashCallerIR.normalizeCode saved
  let born:=WordHashErasedResidentStep.birthLane (WordHashFlatCaller.decode normalized).active.frame prepared
  match prepared with
  | none => ⟨WordHashFlatCaller.decode (WordHashFlatCaller.run WordHashCallerIR.restoreCode normalized),false⟩
  | some next =>
    let installed:=WordHashErasedResidentStep.install next made born
    let out:=WordHashMaterializedCore.execute limit installed heap scratch edit
    let outputs:=outputRegisters limit scratch raw normalized out
    ⟨WordHashFlatCaller.decode (WordHashFlatCaller.run WordHashCallerIR.commitCode outputs),out.accepted⟩
theorem result_equal {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    result limit frame heap scratch edit raw=WordHashCallerStep.result limit frame heap scratch edit raw := by
  simp only [result,WordHashCallerStep.result,WordHashFlatCaller.run_refinement,output_view,
    WordHashMaterializedSetup.registers,WordHashCallerIngress.initialized,WordHashMaterializedSetup.source,
    WordHashCallerStep.initial,WordHashMaterializedCore.execute_equal]
  repeat' first | rfl | (split <;> try simp_all only [])
def execute {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) : WordHashErasedResidentCore.Outcome width :=
  let out:=result limit frame heap scratch edit raw
  ⟨out.state.active.frame,out.state.active.heap,out.accepted⟩
theorem execute_equal {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    execute limit frame heap scratch edit raw=WordHashCallerStep.execute limit frame heap scratch edit raw := by
  simp only [execute,WordHashCallerStep.execute,result_equal]
-- Separate profile of ingress, caller transport and return registration only.
-- Core, producer/preparation and other interior calls remain excluded.
def chargedResult {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) : WordHashCallerStep.Result width × Nat :=
  let input:=WordHashMaterializedSetup.source limit frame heap scratch (word width 0) raw (word width 0)
  let incoming:=WordHashCallerIngress.charged input WordHashCallerIngress.program ⟨fun _=>word width 0,heap⟩
  let saved:=WordHashFlatCaller.charged WordHashCallerIR.saveCode incoming.1
  let made:=WordHashErasedProducer.produce heap (WordHashFlatCaller.decode saved.1).active.frame raw
  let prepared:=WordHashErasedPreparation.prepare limit heap (WordHashFlatCaller.decode saved.1).active.frame (made.map Prod.snd)
  let normalized:=WordHashFlatCaller.charged WordHashCallerIR.normalizeCode saved.1
  let born:=WordHashErasedResidentStep.birthLane (WordHashFlatCaller.decode normalized.1).active.frame prepared
  match prepared with
  | none =>
    let restored:=WordHashFlatCaller.charged WordHashCallerIR.restoreCode normalized.1
    (⟨WordHashFlatCaller.decode restored.1,false⟩,incoming.2+saved.2+normalized.2+restored.2)
  | some next =>
    let installed:=WordHashErasedResidentStep.install next made born
    let out:=WordHashMaterializedCore.execute limit installed heap scratch edit
    let outputs:=WordHashCallerIngress.charged (outputSource limit scratch raw out) WordHashCallerIngress.returnProgram {normalized.1 with heap:=out.heap}
    let committed:=WordHashFlatCaller.charged WordHashCallerIR.commitCode outputs.1
    (⟨WordHashFlatCaller.decode committed.1,out.accepted⟩,incoming.2+saved.2+normalized.2+outputs.2+committed.2)
theorem charged_result_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    result limit frame heap scratch edit raw=(chargedResult limit frame heap scratch edit raw).1 := by
  simp only [result,chargedResult,WordHashMaterializedSetup.registers,WordHashCallerIngress.initializeStore,
    outputRegisters,WordHashCallerIngress.run_erasure,WordHashFlatCaller.run_erasure]
  repeat' first | rfl | (split <;> try simp_all only [])
theorem boundary_bound {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    (chargedResult limit frame heap scratch edit raw).2≤486 := by
  have hi:=WordHashCallerIngress.initialize_work
    (WordHashMaterializedSetup.source limit frame heap scratch (word width 0) raw (word width 0)) (⟨fun _=>word width 0,heap⟩ : Store width)
  have hs : ∀ state : Store width,(WordHashFlatCaller.charged WordHashCallerIR.saveCode state).2≤76 := by
    intro state;have h:=WordHashFlatCaller.work_bound WordHashCallerIR.saveCode state;rw [WordHashCallerIR.transport_bounds.1] at h;exact h
  have hn : ∀ state : Store width,(WordHashFlatCaller.charged WordHashCallerIR.normalizeCode state).2≤48 := by
    intro state;have h:=WordHashFlatCaller.work_bound WordHashCallerIR.normalizeCode state;rw [WordHashCallerIR.normalize_bound] at h;exact h
  have hr : ∀ state : Store width,(WordHashFlatCaller.charged WordHashCallerIR.restoreCode state).2≤76 := by
    intro state;have h:=WordHashFlatCaller.work_bound WordHashCallerIR.restoreCode state;rw [WordHashCallerIR.transport_bounds.2.1] at h;exact h
  have hc : ∀ state : Store width,(WordHashFlatCaller.charged WordHashCallerIR.commitCode state).2≤78 := by
    intro state;have h:=WordHashFlatCaller.work_bound WordHashCallerIR.commitCode state;rw [WordHashCallerIR.transport_bounds.2.2.1] at h;exact h
  have hb : ∀ left right : Store width,238+(WordHashFlatCaller.charged WordHashCallerIR.saveCode left).2+
      (WordHashFlatCaller.charged WordHashCallerIR.normalizeCode right).2≤362 := by
    intro left right;have h:=hs left;have h':=hn right;omega
  unfold chargedResult
  dsimp only
  split
  · rw [hi]
    exact Nat.le_trans (Nat.add_le_add (hb _ _) (hr _)) (by decide)
  · rw [hi,WordHashCallerIngress.return_work]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (hb _ _) 46) (hc _)) (by decide)
end DynamicLexBFS.WordHashMaterializedStep
