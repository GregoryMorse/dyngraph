module
public import PaperCutMeanDomains

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2: the actual partition drain follows the returned pop reply. It uses
the existing linked-list client and protects the certificate key family.
Its budget and full input meaning are instantiated by the preparation caller. -/
namespace DynamicLexBFS.PaperDrainMean
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperLeafFringeMean

def program (width bits : Nat) : List Nat → Program width Unit
  | [] => .halt () 64
  | _::budget => charge 64 (bind (PaperFrontWordPop.program width bits) (fun found =>
      match found with | none => .halt () 0 | some _ => program width bits budget))

theorem source_bounds (budget : List Nat) (part : IndexedRefinement.State Nat) :
    (PaperCutPreparation.drain budget part).words≤1088*budget.length+64 ∧
      (PaperCutPreparation.drain budget part).requests≤32*budget.length := by
  induction budget generalizing part with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons v budget ih =>
    have hp := PaperFrontWordPop.source_bounds part
    have ht := ih (PaperRecordingFront.pop part).value.2
    cases found : (PaperRecordingFront.pop part).value.1 with
    | none =>
      rw [PaperCutPreparation.drain,found]
      dsimp only
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      exact ⟨by omega,by omega⟩
    | some w =>
      rw [PaperCutPreparation.drain,found]
      dsimp only
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      exact ⟨by omega,by omega⟩

structure Correct (bits : Nat) (before : List Entry) (view : View Unit)
    (out : PaperVerifierMeter.Result (IndexedRefinement.State Nat)) : Prop where
  represented : PaperOuterWordModel.Rep bits view.records out.value
  closed : PaperOuterWordModel.Closed bits out.value
  cells : PaperCellWordRange.Cells bits out.value.outer
  frame : PaperMachineFrame.Frame bits before view.records
  words : view.words=out.words
  calls : view.calls=out.requests

theorem program_correct {width : Nat} (bits : Nat) (budget : List Nat) (part : IndexedRefinement.State Nat)
    (records : List Entry) (c : Cursor) (hm : PaperOuterWordModel.Rep bits records part)
    (hc : PaperOuterWordModel.Closed bits part) (hr : PaperCellWordRange.Cells bits part.outer)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) :
    Correct bits records (meaning (program width bits budget) c records) (PaperCutPreparation.drain budget part) := by
  induction budget generalizing part records c with
  | nil => exact ⟨hm,hc,hr,PaperIndexedWordFrame.keeps_refl _ _,rfl,rfl⟩
  | cons v budget ih =>
    have hp := PaperFrontWordPop.program_correct (width:=width) bits records part c hm hc hr hw hrow
    have hf := PaperMachineFrame.pop_frame (width:=width) bits records part c hm hc hr hw hrow
    generalize hfirst : meaning (PaperFrontWordPop.program width bits) c records=first at hp hf
    cases found : (PaperRecordingFront.pop part).value.1 with
    | none =>
      have source : PaperCutPreparation.drain (v::budget) part=
          ⟨(PaperRecordingFront.pop part).value.2,(PaperRecordingFront.pop part).words+64,
            (PaperRecordingFront.pop part).requests⟩ := by rw [PaperCutPreparation.drain,found]
      rw [source,program,meaning_charge,meaning_bind,hfirst]
      dsimp only
      rw [hp.answer,found]
      dsimp only [meaning]
      refine ⟨hp.represented,hp.closed,hp.cells,hf,?_,?_⟩
      · change first.words+0+64=(PaperRecordingFront.pop part).words+64
        rw [hp.words]
      · change first.calls+0=(PaperRecordingFront.pop part).requests
        rw [hp.calls,Nat.add_zero]
    | some w =>
      have ht := ih (PaperRecordingFront.pop part).value.2 first.records first.cursor hp.represented hp.closed hp.cells
      generalize hlast : meaning (program width bits budget) first.cursor first.records=last at ht
      have source : PaperCutPreparation.drain (v::budget) part=
          ⟨(PaperCutPreparation.drain budget (PaperRecordingFront.pop part).value.2).value,
            (PaperRecordingFront.pop part).words+(PaperCutPreparation.drain budget (PaperRecordingFront.pop part).value.2).words+64,
            (PaperRecordingFront.pop part).requests+(PaperCutPreparation.drain budget (PaperRecordingFront.pop part).value.2).requests⟩ := by
        rw [PaperCutPreparation.drain,found]
      rw [source,program,meaning_charge,meaning_bind,hfirst]
      dsimp only
      rw [hp.answer,found]
      dsimp only
      rw [hlast]
      refine ⟨ht.represented,ht.closed,ht.cells,
        PaperIndexedWordFrame.keeps_trans _ records first.records last.records hf ht.frame,?_,?_⟩
      · change first.words+last.words+64=(PaperRecordingFront.pop part).words+
          (PaperCutPreparation.drain budget (PaperRecordingFront.pop part).value.2).words+64
        rw [hp.words,ht.words]
      · change first.calls+last.calls=(PaperRecordingFront.pop part).requests+
          (PaperCutPreparation.drain budget (PaperRecordingFront.pop part).value.2).requests
        rw [hp.calls,ht.calls]

def drain {width : Nat} (bits : Nat) (budget : List Nat) (seed : PaperAffineHash.Seed width) (old : Banks) :
    PaperVerifierMeter.Result Banks :=
  let out := run seed (program width bits budget) old.certificate
  ⟨⟨out.value.2,old.done⟩,PaperVerifierMeter.units out+64,0⟩

structure Post (bits : Nat) (before records : List Entry) (budget : List Nat) (part : IndexedRefinement.State Nat) : Prop where
  represented : PaperOuterWordModel.Rep bits records (PaperCutPreparation.drain budget part).value
  closed : PaperOuterWordModel.Closed bits (PaperCutPreparation.drain budget part).value
  cells : PaperCellWordRange.Cells bits (PaperCutPreparation.drain budget part).value.outer
  frame : PaperMachineFrame.Frame bits before records
  growth : records.length≤before.length+32*budget.length

theorem drain_mean {width : Nat} (bits : Nat) (budget : List Nat) (part : IndexedRefinement.State Nat)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : PaperOuterWordModel.Rep bits records part) (hc : PaperOuterWordModel.Closed bits part)
    (hr : PaperCellWordRange.Cells bits part.outer) (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hroom : records.length+32*budget.length+32<2^(width-2)) :
    ∃ nr nc,
      (∀ seed,Models seed nr doneRecords nc dc (drain bits budget seed (old seed)).value) ∧
      Post bits records nr budget part ∧
      PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (drain bits budget seed (old seed)))≤
        33554432*(budget.length+1)*PaperAffineHash.samples width := by
  let p := program width bits budget
  have hrow : 1<2^bits := Nat.lt_trans (by decide : 1<7) hsize
  have spec : Correct bits records (meaning p cc records) (PaperCutPreparation.drain budget part) :=
    program_correct (width:=width) bits budget part records cc hm hc hr (by omega) hrow
  have bounds := source_bounds budget part
  have callBound : (meaning p cc records).calls≤32*budget.length := by rw [spec.calls];exact bounds.2
  have law := PaperRequestMean.correct_mean (by omega : 2≤width) p (fun seed => (old seed).certificate)
    cc records (fun seed => (hold seed).certificate) (fun seed => (hold seed).certificate_cursor) (by omega)
  have growth := PaperTreeWordState.client_growth p cc records (hold (PaperAffineHash.sample width 0 0)).certificate.words
  generalize _hview : meaning p cc records=view at spec law growth callBound
  have execution : ∀ seed,drain bits budget seed (old seed)=
      ⟨⟨(run seed p (old seed).certificate).value.2,(old seed).done⟩,
        PaperVerifierMeter.units (run seed p (old seed).certificate)+64,0⟩ := by intro seed;rfl
  refine ⟨view.records,view.cursor,?_,⟨spec.represented,spec.closed,spec.cells,spec.frame,by omega⟩,?_⟩
  · intro seed
    rw [execution seed]
    have h:=law.1 seed
    generalize _hout : run seed p (old seed).certificate=out at h ⊢
    exact ⟨h.1,h.2.2,(hold seed).done,(hold seed).done_cursor⟩
  · have cost : (fun seed => PaperVerifierMeter.units (drain bits budget seed (old seed)))=
        (fun seed => PaperVerifierMeter.units (run seed p (old seed).certificate)+64) := by
      funext seed;exact (congrArg PaperVerifierMeter.units (execution seed)).trans (Nat.add_zero _)
    rw [cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    have volume : view.words+262144*(view.calls+1)≤16777216*(budget.length+1) := by
      rw [spec.words,spec.calls]
      have h1:=bounds.1;have h2:=bounds.2;omega
    have ma := Nat.le_trans law.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) volume)
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at ma ⊢
    omega

end DynamicLexBFS.PaperDrainMean
