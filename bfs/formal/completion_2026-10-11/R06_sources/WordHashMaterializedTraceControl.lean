import WordHashMaterializedTraceErase
import WordHashMaterializedControl
set_option autoImplicit false
namespace DynamicLexBFS.WordHashMaterializedTraceControl
open WordHashLookupPacket WordHashFlatControl WordHashControlFrames
open WordHashMaterializedTraceBank (Call)
open WordHashHeapMigration (State oldState newState installOld installNew)
def put {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key value : Word width) :=
  WordHashMaterializedTraceBank.put limit (WordHashMaterializedBank.refresh template destination data scratch) destination data.memory scratch key value
theorem put_erasure {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key value : Word width) :
    (put limit template destination data scratch key value).1=WordHashMaterializedControl.put limit template destination data scratch key value ∧
      (put limit template destination data scratch key value).2.length=1 := by
  exact WordHashMaterializedTraceBank.put_erasure limit (WordHashMaterializedBank.refresh template destination data scratch) destination data.memory scratch key value
def erase {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) :=
  WordHashMaterializedTraceErase.erase limit (WordHashMaterializedBank.refresh template destination data scratch) destination data.memory scratch key
theorem erase_erasure {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) :
    (erase limit template destination data scratch key).1=WordHashMaterializedControl.erase limit template destination data scratch key ∧
      (erase limit template destination data scratch key).2.length≤2*(WordHashABIControl.erase (WordHashABIErase.program width) limit template destination data scratch key).2 := by
  have hd:=WordHashMaterializedTraceErase.erase_erasure limit (WordHashMaterializedBank.refresh template destination data scratch) destination data.memory scratch key
  have hb:=WordHashMaterializedTraceErase.erase_trace_bound limit (WordHashMaterializedBank.refresh template destination data scratch) destination data.memory scratch key
  have hr:=WordHashMaterializedBank.refresh_erasure template destination data scratch
  dsimp only [erase,WordHashMaterializedControl.erase]
  refine ⟨hd,?_⟩
  rw [hr] at hb
  exact hb
abbrev Result (width : Nat) := WordHashMaterializedControl.Outcome width × List (Call width)
def dual {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) : Result width :=
  let placed:=put limit template true (newState state) scratch key value
  match WordHashMaterializedControl.value placed.1 with
  | none => (⟨{state with memory:=placed.1.1.memory},false⟩,placed.2)
  | some stored =>
    let both:=installNew state stored
    let removed:=erase limit template false (oldState both) scratch key
    (⟨installOld both removed.1,true⟩,placed.2++removed.2)
theorem dual_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) :
    (dual limit template state scratch key value).1=WordHashMaterializedControl.dual limit template state scratch key value := by
  simp only [dual,WordHashMaterializedControl.dual,(put_erasure limit template true (newState state) scratch key value).1,
    (fun data=>(erase_erasure limit template false data scratch key).1)]
  split <;> simp_all only []
theorem dual_trace_bound {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) :
    (dual limit template state scratch key value).2.length≤
      2*(WordHashABIControl.dual (WordHashABIErase.program width) limit template state scratch key value).hashes := by
  have hp:=WordHashMaterializedControl.put_erasure limit template true (newState state) scratch key value
  simp only [dual,WordHashABIControl.dual,(put_erasure limit template true (newState state) scratch key value).1,
    hp,WordHashMaterializedControl.value_projection]
  split <;> try simp_all only []
  · rw [(put_erasure limit template true (newState state) scratch key value).2];omega
  · rw [List.length_append,(put_erasure limit template true (newState state) scratch key value).2]
    exact Nat.le_trans (Nat.add_le_add_left (erase_erasure limit template false _ scratch key).2 1) (by omega)
def transfer {width : Nat} (limit : Word width) (template : Frame width) (state : State width) (scratch : Packet width) : Result width :=
  let ctx:=WordHashWordFields.environment width (WordHashFramedBank.start limit template false) (capacity template false).val state.oldHead state.oldCount
  let loaded:=WordHashErasedWordProgram.run ctx WordHashWordRecordLoad.loadCode (WordHashWordTransfer.tailInput state)
  if WordHashErasedWordProgram.test ctx loaded WordHashWordTransfer.missing then (⟨{state with memory:=loaded.memory},false⟩,[])
  else dual limit template {state with memory:=loaded.memory} scratch loaded.packet.key loaded.packet.value
theorem transfer_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width) (scratch : Packet width) :
    (transfer limit template state scratch).1=WordHashMaterializedControl.transfer limit template state scratch := by
  simp only [transfer,WordHashMaterializedControl.transfer]
  split
  · rfl
  · exact dual_erasure limit template _ scratch _ _
theorem transfer_trace_bound {width : Nat} (limit : Word width) (template : Frame width) (state : State width) (scratch : Packet width) :
    (transfer limit template state scratch).2.length≤
      2*(WordHashABIControl.transfer (WordHashABIErase.program width) limit template state scratch).hashes := by
  simp only [transfer,WordHashABIControl.transfer,WordHashErasedWordProgram.run_erasure,WordHashErasedWordProgram.test_erasure]
  split
  · change 0≤0;omega
  · exact dual_trace_bound limit template _ scratch _ _
def batch {width : Nat} (limit : Word width) (template : Frame width) (remaining : Word width)
    (state : State width) (scratch : Packet width) : Result width :=
  if _hz : remaining.val=0 then (⟨state,true⟩,[]) else if state.oldCount.val=0 then (⟨state,true⟩,[]) else
    let stepped:=transfer limit template state scratch
    let tail:=batch limit template (word width (remaining.val-1)) stepped.1.state scratch
    (⟨tail.1.state,true⟩,stepped.2++tail.2)
termination_by remaining.val
decreasing_by rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
theorem batch_erasure {width : Nat} (limit : Word width) (template : Frame width) (remaining : Word width)
    (state : State width) (scratch : Packet width) :
    (batch limit template remaining state scratch).1=WordHashMaterializedControl.batch limit template remaining state scratch := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    rw [batch,WordHashMaterializedControl.batch]
    by_cases hz : remaining.val=0
    · simp only [hz,dite_true]
    · simp only [hz,dite_false,transfer_erasure]
      split
      · rfl
      · have hd : (word width (remaining.val-1)).val<remaining.val := by rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
        rw [ih _ hd _ _ rfl]
theorem batch_trace_bound {width : Nat} (limit : Word width) (template : Frame width) (remaining : Word width)
    (state : State width) (scratch : Packet width) :
    (batch limit template remaining state scratch).2.length≤
      2*(WordHashABIControl.batch (WordHashABIErase.program width) limit template remaining state scratch).hashes := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    rw [batch,WordHashABIControl.batch]
    by_cases hz : remaining.val=0
    · simp only [hz,dite_true];change 0≤0;omega
    · simp only [hz,dite_false]
      split
      · change 0≤0;omega
      · have hd : (word width (remaining.val-1)).val<remaining.val := by rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
        have ht:=ih _ hd (word width (remaining.val-1)) (transfer limit template state scratch).1.state rfl
        have hs:=transfer_trace_bound limit template state scratch
        simp only [transfer_erasure,WordHashMaterializedControl.transfer_erasure,WordHashMaterializedControl.projection] at ht ⊢
        simp only [List.length_append]
        omega
def scheduledPut {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) : Result width :=
  let edited:=dual limit template state scratch key value
  if edited.1.accepted then
    let migrated:=batch limit template (word width 4) edited.1.state scratch
    (⟨migrated.1.state,true⟩,edited.2++migrated.2)
  else (⟨edited.1.state,false⟩,edited.2)
theorem scheduled_put_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) :
    (scheduledPut limit template state scratch key value).1=WordHashMaterializedControl.scheduledPut limit template state scratch key value := by
  simp only [scheduledPut,WordHashMaterializedControl.scheduledPut,dual_erasure,batch_erasure]
  split <;> rfl
theorem scheduled_put_trace_bound {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) :
    (scheduledPut limit template state scratch key value).2.length≤
      2*(WordHashABIControl.scheduledPut (WordHashABIErase.program width) limit template state scratch key value).hashes := by
  simp only [scheduledPut,WordHashABIControl.scheduledPut,dual_erasure,WordHashMaterializedControl.dual_erasure,WordHashMaterializedControl.projection]
  split <;> dsimp only
  · rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add (dual_trace_bound limit template state scratch key value) (batch_trace_bound limit template (word width 4) _ scratch)) (by omega)
  · exact dual_trace_bound limit template state scratch key value
def eraseBoth {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) : Result width :=
  let first:=erase limit template false (oldState state) scratch key
  let both:=installOld state first.1
  let second:=erase limit template true (newState both) scratch key
  (⟨installNew both second.1,true⟩,first.2++second.2)
theorem erase_both_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) :
    (eraseBoth limit template state scratch key).1=WordHashMaterializedControl.eraseBoth limit template state scratch key := by
  simp only [eraseBoth,WordHashMaterializedControl.eraseBoth,(fun destination data=>(erase_erasure limit template destination data scratch key).1)]
theorem erase_both_trace_bound {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) :
    (eraseBoth limit template state scratch key).2.length≤
      2*(WordHashABIControl.eraseBoth (WordHashABIErase.program width) limit template state scratch key).hashes := by
  simp only [eraseBoth,WordHashABIControl.eraseBoth,(fun destination data=>(erase_erasure limit template destination data scratch key).1),
    WordHashMaterializedControl.erase_erasure,List.length_append]
  exact Nat.le_trans (Nat.add_le_add (erase_erasure limit template false (oldState state) scratch key).2 (erase_erasure limit template true _ scratch key).2) (by omega)
def scheduledErase {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) : Result width :=
  let edited:=eraseBoth limit template state scratch key
  let migrated:=batch limit template (word width 4) edited.1.state scratch
  (⟨migrated.1.state,true⟩,edited.2++migrated.2)
theorem scheduled_erase_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) :
    (scheduledErase limit template state scratch key).1=WordHashMaterializedControl.scheduledErase limit template state scratch key := by
  simp only [scheduledErase,WordHashMaterializedControl.scheduledErase,erase_both_erasure,batch_erasure]
theorem scheduled_erase_trace_bound {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) :
    (scheduledErase limit template state scratch key).2.length≤
      2*(WordHashABIControl.scheduledErase (WordHashABIErase.program width) limit template state scratch key).hashes := by
  simp only [scheduledErase,WordHashABIControl.scheduledErase,erase_both_erasure,WordHashMaterializedControl.erase_both_erasure,WordHashMaterializedControl.projection,List.length_append]
  exact Nat.le_trans (Nat.add_le_add (erase_both_trace_bound limit template state scratch key) (batch_trace_bound limit template (word width 4) _ scratch)) (by omega)
end DynamicLexBFS.WordHashMaterializedTraceControl
