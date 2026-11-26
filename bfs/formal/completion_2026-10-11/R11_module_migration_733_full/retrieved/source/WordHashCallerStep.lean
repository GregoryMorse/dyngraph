module
public import WordHashCallerCore
public import WordHashErasedResidentStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCallerStep
open WordHashLookupPacket WordHashFlatControl
structure Result (width : Nat) where
  state : WordHashCallerIR.State width
  accepted : Bool
def initial {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) : WordHashCallerIR.State width :=
  WordHashCallerSetup.initial limit frame false heap scratch (word width 0) raw (word width 0)
-- The return bank is the output view of the actually computed callee result.
-- This is not an input contract supplying a hypothetical future frame.
-- Its physical placement/materialization remains a separate obligation.
def returned {width : Nat} (state : WordHashCallerIR.State width) (out : WordHashErasedResidentCore.Outcome width) : WordHashCallerIR.State width :=
  {state with returned:=out.frame,active:={state.active with heap:=out.heap}}
def result {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) : Result width :=
  let saved:=WordHashCallerIR.run WordHashCallerIR.saveCode (initial limit frame heap scratch raw)
  let made:=WordHashErasedProducer.produce heap saved.active.frame raw
  let prepared:=WordHashErasedPreparation.prepare limit heap saved.active.frame (made.map Prod.snd)
  let normalized:=WordHashCallerIR.run WordHashCallerIR.normalizeCode saved
  let born:=WordHashErasedResidentStep.birthLane normalized.active.frame prepared
  match prepared with
  | none => ⟨WordHashCallerIR.run WordHashCallerIR.restoreCode normalized,false⟩
  | some next =>
    let installed:=WordHashErasedResidentStep.install next made born
    let out:=WordHashCallerCore.execute limit installed heap scratch edit
    ⟨WordHashCallerIR.run WordHashCallerIR.commitCode (returned normalized out),out.accepted⟩
theorem result_refinement {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    let actual:=result limit frame heap scratch edit raw
    let old:=WordHashErasedResidentStep.execute limit frame heap scratch edit raw
    actual.state.active.frame=old.frame ∧ actual.state.active.heap=old.heap ∧ actual.accepted=old.accepted ∧ actual.state.active.packet=scratch := by
  simp only [result,WordHashErasedResidentStep.execute,WordHashCallerIR.save_output,WordHashCallerIR.normalize_output,
    WordHashCallerIR.restore_output,WordHashCallerIR.commit_output,WordHashCallerCore.execute_equal,
    initial,WordHashCallerSetup.initial,WordHashABICallSetup.initial,returned]
  split <;> simp_all only [] <;> exact ⟨True.intro,True.intro,True.intro,True.intro⟩
def execute {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) : WordHashErasedResidentCore.Outcome width :=
  let out:=result limit frame heap scratch edit raw
  ⟨out.state.active.frame,out.state.active.heap,out.accepted⟩
theorem execute_equal {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    execute limit frame heap scratch edit raw=WordHashErasedResidentStep.execute limit frame heap scratch edit raw := by
  have h:=result_refinement limit frame heap scratch edit raw
  unfold execute
  dsimp only at h ⊢
  rw [h.1,h.2.1,h.2.2.1]
-- This interpreter counts only the three caller-transport IR phases.
-- Producer/preparation/core, ports elsewhere and dispatch remain separate.
def chargedResult {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) : Result width × Nat :=
  let saved:=WordHashCallerIR.charged WordHashCallerIR.saveCode (initial limit frame heap scratch raw)
  let made:=WordHashErasedProducer.produce heap saved.1.active.frame raw
  let prepared:=WordHashErasedPreparation.prepare limit heap saved.1.active.frame (made.map Prod.snd)
  let normalized:=WordHashCallerIR.charged WordHashCallerIR.normalizeCode saved.1
  let born:=WordHashErasedResidentStep.birthLane normalized.1.active.frame prepared
  match prepared with
  | none =>
    let restored:=WordHashCallerIR.charged WordHashCallerIR.restoreCode normalized.1
    (⟨restored.1,false⟩,saved.2+normalized.2+restored.2)
  | some next =>
    let installed:=WordHashErasedResidentStep.install next made born
    let out:=WordHashCallerCore.execute limit installed heap scratch edit
    let committed:=WordHashCallerIR.charged WordHashCallerIR.commitCode (returned normalized.1 out)
    (⟨committed.1,out.accepted⟩,saved.2+normalized.2+committed.2)
theorem charged_result_erasure {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    result limit frame heap scratch edit raw=(chargedResult limit frame heap scratch edit raw).1 := by
  simp only [result,chargedResult,WordHashCallerIR.run_erasure]
  split <;> simp_all only []
theorem movement_bound {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    (chargedResult limit frame heap scratch edit raw).2≤202 := by
  have hs:=WordHashCallerIR.work_bound WordHashCallerIR.saveCode (initial limit frame heap scratch raw)
  rw [WordHashCallerIR.transport_bounds.1] at hs
  have hn:=WordHashCallerIR.work_bound WordHashCallerIR.normalizeCode
    (WordHashCallerIR.charged WordHashCallerIR.saveCode (initial limit frame heap scratch raw)).1
  rw [WordHashCallerIR.normalize_bound] at hn
  have hr : ∀ state : WordHashCallerIR.State width,(WordHashCallerIR.charged WordHashCallerIR.restoreCode state).2≤76 := by
    intro state;have h:=WordHashCallerIR.work_bound WordHashCallerIR.restoreCode state;rw [WordHashCallerIR.transport_bounds.2.1] at h;exact h
  have hc : ∀ state : WordHashCallerIR.State width,(WordHashCallerIR.charged WordHashCallerIR.commitCode state).2≤78 := by
    intro state;have h:=WordHashCallerIR.work_bound WordHashCallerIR.commitCode state;rw [WordHashCallerIR.transport_bounds.2.2.1] at h;exact h
  unfold chargedResult
  dsimp only
  split
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hs hn) (hr _)) (by decide)
  · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hs hn) (hc _)) (by decide)
end DynamicLexBFS.WordHashCallerStep
