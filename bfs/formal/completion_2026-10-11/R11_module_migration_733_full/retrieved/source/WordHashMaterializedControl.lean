module
public import WordHashMaterializedErase
public import WordHashABIControl

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashMaterializedControl
open WordHashLookupPacket WordHashFlatControl WordHashControlFrames
open WordHashWordProgram (Machine)
open WordHashHeapMigration (State oldState newState installOld installNew)
structure Outcome (width : Nat) where
  state : State width
  accepted : Bool
-- A proof adapter only; executable procedures below do not call projection.
def projection {width : Nat} (out : WordHashABIControl.Outcome width) : Outcome width := ⟨out.state,out.accepted⟩
def put {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key value : Word width) : Machine width × Word width :=
  WordHashMaterializedBank.put limit (WordHashMaterializedBank.refresh template destination data scratch) destination data.memory scratch key value
theorem put_erasure {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key value : Word width) :
    let old:=WordHashABIControl.put (WordHashABIErase.program width) limit template destination data scratch key value
    put limit template destination data scratch key value=(old.machine,old.remaining) := by
  simp only [put,WordHashABIControl.put,WordHashABIErase.program,WordHashMaterializedBank.refresh_erasure,WordHashMaterializedBank.put_erasure]
def erase {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) : WordHashHeapPut.State width :=
  WordHashMaterializedErase.erase limit (WordHashMaterializedBank.refresh template destination data scratch) destination data.memory scratch key
theorem erase_erasure {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) :
    erase limit template destination data scratch key=
      (WordHashABIControl.erase (WordHashABIErase.program width) limit template destination data scratch key).1.bank := by
  simp only [erase,WordHashABIControl.erase,WordHashABIErase.program,WordHashMaterializedBank.refresh_erasure,WordHashMaterializedErase.erase_erasure]
def value {width : Nat} (out : Machine width × Word width) : Option (WordHashHeapPut.State width) :=
  if out.1.packet.answerTag.val=0 then none else some (WordHashWordInsert.result out.1)
theorem value_projection {width : Nat} (out : WordHashWordLookupLoop.Outcome width) :
    value (out.machine,out.remaining)=WordHashWordPut.value out := rfl
def dual {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key valueWord : Word width) : Outcome width :=
  let placed:=put limit template true (newState state) scratch key valueWord
  match value placed with
  | none => ⟨{state with memory:=placed.1.memory},false⟩
  | some stored =>
    let both:=installNew state stored
    ⟨installOld both (erase limit template false (oldState both) scratch key),true⟩
theorem dual_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key valueWord : Word width) :
    dual limit template state scratch key valueWord=
      projection (WordHashABIControl.dual (WordHashABIErase.program width) limit template state scratch key valueWord) := by
  simp only [dual,WordHashABIControl.dual,put_erasure,value_projection,erase_erasure]
  split <;> simp_all only [projection]
def transfer {width : Nat} (limit : Word width) (template : Frame width) (state : State width) (scratch : Packet width) : Outcome width :=
  let ctx:=WordHashWordFields.environment width (WordHashFramedBank.start limit template false)
    (capacity template false).val state.oldHead state.oldCount
  let loaded:=WordHashErasedWordProgram.run ctx WordHashWordRecordLoad.loadCode (WordHashWordTransfer.tailInput state)
  if WordHashErasedWordProgram.test ctx loaded WordHashWordTransfer.missing then ⟨{state with memory:=loaded.memory},false⟩
  else dual limit template {state with memory:=loaded.memory} scratch loaded.packet.key loaded.packet.value
theorem transfer_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width) (scratch : Packet width) :
    transfer limit template state scratch=
      projection (WordHashABIControl.transfer (WordHashABIErase.program width) limit template state scratch) := by
  simp only [transfer,WordHashABIControl.transfer,WordHashErasedWordProgram.run_erasure,WordHashErasedWordProgram.test_erasure,dual_erasure]
  split <;> rfl
def batch {width : Nat} (limit : Word width) (template : Frame width) (remaining : Word width)
    (state : State width) (scratch : Packet width) : Outcome width :=
  if hz : remaining.val=0 then ⟨state,true⟩ else
    if state.oldCount.val=0 then ⟨state,true⟩ else
      let stepped:=transfer limit template state scratch
      let tail:=batch limit template (word width (remaining.val-1)) stepped.state scratch
      ⟨tail.state,true⟩
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
theorem batch_erasure {width : Nat} (limit : Word width) (template : Frame width) (remaining : Word width)
    (state : State width) (scratch : Packet width) :
    batch limit template remaining state scratch=
      projection (WordHashABIControl.batch (WordHashABIErase.program width) limit template remaining state scratch) := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    rw [batch,WordHashABIControl.batch]
    by_cases hz : remaining.val=0
    · simp only [hz,dite_true];rfl
    · simp only [hz,dite_false,transfer_erasure]
      split
      · rfl
      · have hd : (word width (remaining.val-1)).val<remaining.val := by
          rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
        rw [ih _ hd _ _ rfl]
        rfl
def scheduledPut {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key valueWord : Word width) : Outcome width :=
  let edited:=dual limit template state scratch key valueWord
  if edited.accepted then ⟨(batch limit template (word width 4) edited.state scratch).state,true⟩ else ⟨edited.state,false⟩
theorem scheduled_put_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key valueWord : Word width) :
    scheduledPut limit template state scratch key valueWord=
      projection (WordHashABIControl.scheduledPut (WordHashABIErase.program width) limit template state scratch key valueWord) := by
  simp only [scheduledPut,WordHashABIControl.scheduledPut,dual_erasure,batch_erasure,projection]
  split <;> rfl
def eraseBoth {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) : Outcome width :=
  let both:=installOld state (erase limit template false (oldState state) scratch key)
  ⟨installNew both (erase limit template true (newState both) scratch key),true⟩
theorem erase_both_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) :
    eraseBoth limit template state scratch key=
      projection (WordHashABIControl.eraseBoth (WordHashABIErase.program width) limit template state scratch key) := by
  simp only [eraseBoth,WordHashABIControl.eraseBoth,erase_erasure,projection]
def scheduledErase {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) : Outcome width :=
  let edited:=eraseBoth limit template state scratch key
  ⟨(batch limit template (word width 4) edited.state scratch).state,true⟩
theorem scheduled_erase_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) :
    scheduledErase limit template state scratch key=
      projection (WordHashABIControl.scheduledErase (WordHashABIErase.program width) limit template state scratch key) := by
  simp only [scheduledErase,WordHashABIControl.scheduledErase,erase_both_erasure,batch_erasure,projection]
end DynamicLexBFS.WordHashMaterializedControl
