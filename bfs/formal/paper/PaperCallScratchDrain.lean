module
public import PaperCallScratchBase

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 next-call dependency: the actual reply-driven partition drain
preserves the memo reset proved for its preceding fringe reconstruction. -/
namespace DynamicLexBFS.PaperCallScratchDrain
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperLeafFringeMean
open PaperDrainMean

theorem program_frame {width : Nat} (bits : Nat) (budget : List Nat)
    (part : IndexedRefinement.State Nat) (records : List Entry) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records part)
    (hc : PaperOuterWordModel.Closed bits part)
    (hr : PaperCellWordRange.Cells bits part.outer)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) :
    PaperInitializerMemoCells.Frame bits records (meaning (program width bits budget) c records).records := by
  induction budget generalizing part records c with
  | nil => exact PaperIndexedWordFrame.keeps_refl _ _
  | cons v budget ih =>
    let first := meaning (PaperFrontWordPop.program width bits) c records
    have hp := PaperFrontWordPop.program_correct (width:=width) bits records part c hm hc hr hw hrow
    have hf := PaperInitializerMemoCells.pop_frame (width:=width) bits records part c hm hc hr hw hrow
    have tail := ih (PaperRecordingFront.pop part).value.2 first.records first.cursor
      hp.represented hp.closed hp.cells
    simp only [program,PaperRequestBind.meaning_charge,PaperRequestBind.meaning_bind]
    cases found : (PaperRecordingFront.pop part).value.1 with
    | none =>
      rw [hp.answer,found]
      exact hf
    | some w =>
      rw [hp.answer,found]
      exact PaperIndexedWordFrame.keeps_trans _ records first.records _ hf tail

theorem drain_mean {width : Nat} (bits : Nat) (budget : List Nat) (part : IndexedRefinement.State Nat)
    (records doneRecords : List Entry) (cc dc : Cursor) (old : PaperAffineHash.Seed width → Banks)
    (hold : ∀ seed,Models seed records doneRecords cc dc (old seed))
    (hm : PaperOuterWordModel.Rep bits records part) (hc : PaperOuterWordModel.Closed bits part)
    (hr : PaperCellWordRange.Cells bits part.outer) (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (memo : PaperPositionWordModel.Rep bits records (fun _ => none))
    (hroom : records.length+32*budget.length+32<2^(width-2)) :
    ∃ nr nc,
      (∀ seed,Models seed nr doneRecords nc dc (drain bits budget seed (old seed)).value) ∧
      Post bits records nr budget part ∧
      PaperPositionWordModel.Rep bits nr (fun _ => none) ∧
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
  have frame := program_frame (width:=width) bits budget part records cc hm hc hr (by omega) hrow
  have empty := PaperRegistrationPart.memo_transport bits records _ (fun _ => none) memo frame
  generalize _hview : meaning p cc records=view at spec law growth callBound empty
  have execution : ∀ seed,drain bits budget seed (old seed)=
      ⟨⟨(run seed p (old seed).certificate).value.2,(old seed).done⟩,
        PaperVerifierMeter.units (run seed p (old seed).certificate)+64,0⟩ := by intro seed;rfl
  refine ⟨view.records,view.cursor,?_,⟨spec.represented,spec.closed,spec.cells,spec.frame,by omega⟩,empty,?_⟩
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

end DynamicLexBFS.PaperCallScratchDrain
