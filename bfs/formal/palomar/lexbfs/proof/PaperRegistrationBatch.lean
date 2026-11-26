module
public import PaperRegistrationBatchSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Actual reply-driven registration loop. Counters for the next iteration
are the preceding caller's returned answer; all logical and numeric entry
conditions are derived in the induction, never supplied as a future family. -/
namespace DynamicLexBFS.PaperRegistrationBatch
open PaperBankProgram PaperGraphSupport

def program (width bits : Nat) : (PaperRegistrationRoot.Regs × Nat) → List Nat → Program width (PaperRegistrationRoot.Regs × Nat)
  | regs,[] => .halt regs 64
  | regs,v::rest => charge 64 (bind
      (PaperRegistrationEntry.program width bits regs.1.1 regs.1.2.1 regs.1.2.2 regs.2 v)
      (fun next => program width bits next rest))

structure Post (bits : Nat) (before : Records) (view : View (PaperRegistrationRoot.Regs × Nat))
    (state : PaperStoredRegistration.State Nat) (count : Nat) : Prop where
  represented : PaperMachineWord.Rep bits (view.records .certificate) state.base.base.base.core.machine.base
  closed : PaperMachineWord.Closed bits state.base.base.base.core.machine.base
  done : PaperPositionWordModel.Rep bits (view.records .done) state.base.base.base.core.machine.done
  done_closed : PaperFringeMean.Closed bits state.base.base.base.core.machine.done
  memo : PaperPositionWordModel.Rep bits (view.records .certificate) (fun _ => none)
  other : ∀ bank,bank≠.certificate → bank≠.done → view.records bank=before bank
  answer : view.answer=PaperRegistrationEntry.payload state
  words : view.words≤32832*count+64
  calls : view.calls≤128*count

theorem correct {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V order vertices : List Nat)
    (state : PaperStoredRegistration.State Nat) (hm : PaperStoredRegistration.Model E r V order state)
    (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
    (records : Records) (cursors : Cursors)
    (represented : PaperMachineWord.Rep bits (records .certificate) state.base.base.base.core.machine.base)
    (closed : PaperMachineWord.Closed bits state.base.base.base.core.machine.base)
    (done : PaperPositionWordModel.Rep bits (records .done) state.base.base.base.core.machine.done)
    (doneClosed : PaperFringeMean.Closed bits state.base.base.base.core.machine.done)
    (memo : PaperPositionWordModel.Rep bits (records .certificate) (fun _ => none))
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (labels : ∀ v,v∈vertices → PaperMemberWordModel.Vertex bits v)
    (nodeRoom : state.base.base.base.core.machine.base.certificate.next+2*vertices.length+2<2^bits)
    (slotRoom : PaperMemberWordModel.Cell bits (state.base.base.base.core.machine.base.nextSlot+vertices.length+1))
    (registeredRoom : state.base.base.base.core.registered+vertices.length+1<2^bits) :
    Post bits records (meaning (program width bits (PaperRegistrationEntry.payload state) vertices) records cursors)
      (PaperRegistrationBatchSource.apply state vertices) vertices.length := by
  induction vertices generalizing V state records cursors with
  | nil =>
    exact ⟨represented,closed,done,doneClosed,memo,fun _ _ _ => rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons v rest ih =>
    let next := (PaperEndpointRegistration.ensure state v).1
    let first := meaning (PaperRegistrationEntry.program width bits state.base.base.base.core.machine.base.certificate.next
      state.base.base.base.core.machine.base.nextSlot state.tip state.base.base.base.core.registered v) records cursors
    have oneSlot : PaperMemberWordModel.Cell bits (state.base.base.base.core.machine.base.nextSlot+1) :=
      PaperMachineWordLoop.cell_mono bits _ _ (by omega) slotRoom
    have oneNode : state.base.base.base.core.machine.base.certificate.next+2<2^bits := by omega
    have oneRegistered : state.base.base.base.core.registered+1<2^bits := by omega
    have checked := PaperRegistrationEntry.program_correct (width:=width) bits E r v V order state hm hr hn hs records cursors
      represented closed done doneClosed memo hw hsize (labels v List.mem_cons_self) oneNode oneSlot oneRegistered
    have nextModel := (PaperEndpointRegistration.ensure_correct E r V order state v hm hr hn hs).1
    have growth := PaperRegistrationBatchSource.ensure_growth state v
    have nextNode : next.base.base.base.core.machine.base.certificate.next+2*rest.length+2<2^bits := by
      simp only [List.length_cons,Nat.mul_succ] at nodeRoom
      have bound : next.base.base.base.core.machine.base.certificate.next≤state.base.base.base.core.machine.base.certificate.next+2 := growth.1
      omega
    have nextSlot : PaperMemberWordModel.Cell bits (next.base.base.base.core.machine.base.nextSlot+rest.length+1) :=
      PaperMachineWordLoop.cell_mono bits _ _ (by
        have bound : next.base.base.base.core.machine.base.nextSlot≤state.base.base.base.core.machine.base.nextSlot+1 := growth.2.1
        simp only [List.length_cons];omega) slotRoom
    have nextRegistered : next.base.base.base.core.registered+rest.length+1<2^bits := by
      have bound : next.base.base.base.core.registered≤state.base.base.base.core.registered+1 := growth.2.2
      simp only [List.length_cons] at registeredRoom
      omega
    let later := meaning (program width bits (PaperRegistrationEntry.payload next) rest) first.records first.cursors
    have tail := ih (includeVertex V v) next nextModel (include_subset V v hr) (include_unique V v hn)
      (support_mono E V _ hs (include_subset V v)) first.records first.cursors checked.represented checked.closed checked.done
      checked.done_closed checked.memo (fun w h => labels w (List.mem_cons_of_mem _ h)) nextNode nextSlot nextRegistered
    have normalized : meaning (program width bits (PaperRegistrationEntry.payload state) (v::rest)) records cursors=
        ⟨later.answer,later.records,later.cursors,first.words+later.words+64,first.calls+later.calls⟩ := by
      rw [program,meaning_charge,meaning_bind]
      dsimp only [PaperRegistrationEntry.payload,PaperRegistrationRoot.registers]
      rw [checked.answer]
    rw [normalized]
    refine ⟨tail.represented,tail.closed,tail.done,tail.done_closed,tail.memo,?_,tail.answer,?_,?_⟩
    · intro bank cert done
      exact (tail.other bank cert done).trans (checked.other bank cert done)
    · have firstWords : first.words≤32768 := checked.words
      have tailWords : later.words≤32832*rest.length+64 := tail.words
      change first.words+later.words+64≤32832*(v::rest).length+64
      simp only [List.length_cons,Nat.mul_succ];omega
    · have firstCalls : first.calls≤128 := checked.calls
      have tailCalls : later.calls≤128*rest.length := tail.calls
      change first.calls+later.calls≤128*(v::rest).length
      simp only [List.length_cons,Nat.mul_succ];omega

end DynamicLexBFS.PaperRegistrationBatch
