module
public import PaperRecordingWordGraph

@[expose] public section

namespace DynamicLexBFS.PaperRecordingWordFrame
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperIndexedWordFrame
open PaperMemberWordModel PaperMachineFrame

theorem append_frame {width : Nat} (bits target : Nat) (vs : List Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor) (hm : PaperOuterWordModel.Rep bits records state)
    (hc : PaperOuterWordModel.Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : ∀ v,v∈vs → Vertex bits v) (ht : Cell bits target) :
    Frame bits records (meaning (PaperOuterWordProgram.appendCell width bits target vs) c records).records := by
  let first := meaning (PaperMemberWordLoops.batch width bits true target vs) c records
  have hp := PaperOuterWordProgram.batch_correct bits true target vs records state c hm hc hw hrow hv ht
  have hf := batch_frame bits true target vs records state.members c hm.members hc.members hw hrow hv ht
  have hl := outer_frame bits .insert 0 target first.records
    ⟨(PaperMemberWordLoops.batchSource true target vs state.members).value,state.outer⟩ first.cursor hp.represented hp.closed hw
    (Nat.two_pow_pos bits) (cell_bound bits target ht)
  simp only [PaperOuterWordProgram.appendCell,meaning_charge,meaning_bind]
  exact keeps_trans _ records first.records _ hf hl

theorem focus_branch_frame {width : Nat} (bits v cell front : Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor) (hm : PaperOuterWordModel.Rep bits records state)
    (hc : PaperOuterWordModel.Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : Vertex bits v) (ht : Cell bits cell) :
    Frame bits records (meaning (PaperFrontWordFocus.branch width bits v cell front) c records).records := by
  by_cases hb : cell=front ∧ cell≠0
  · let p := PaperMemberWordProgram.program width bits .erase v 0
    let first := meaning p c records
    let erased := PaperMemberWordProgram.source .erase state.members v 0
    have hp := PaperMemberWordCorrect.program_correct bits .erase v 0 records state.members c hm.members hc.members hw hrow hv (PaperCellWordRange.zero_cell bits)
    have hf := member_frame bits .erase v 0 records state.members c hm.members hc.members hw hrow hv (PaperCellWordRange.zero_cell bits)
    have hl := member_frame bits .prepend v cell first.records erased.value first.cursor hp.represented hp.closed hw hrow hv ht
    simp only [PaperFrontWordFocus.branch,ite_eq_left hb,meaning_bind,meaning]
    exact keeps_trans _ records first.records _ hf hl
  · simp only [PaperFrontWordFocus.branch,ite_eq_right hb]
    exact keeps_refl _ _

theorem focus_owner_frame {width : Nat} (bits v : Nat) (records : List Entry) (state : IndexedRefinement.State Nat)
    (c : Cursor) (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : Vertex bits v) :
    Frame bits records (meaning (PaperFrontWordFocus.afterOwner width bits v (state.members.owner v)) c records).records := by
  cases ho : state.members.owner v with
  | none => exact keeps_refl _ _
  | some cell =>
    have ht := hc.members.owners v cell (vertex_bound bits v hv) ho
    have hf := focus_branch_frame bits v cell (state.outer.next 0) records state (PaperLinearPolicy.choose c records.length)
      hm hc hw hrow hv ht
    simp only [PaperFrontWordFocus.afterOwner,meaning_bind]
    rw [PaperFrontWordRead.front_meaning bits records state c hm hw]
    exact hf

theorem focus_frame {width : Nat} (bits v : Nat) (records : List Entry) (state : IndexedRefinement.State Nat)
    (c : Cursor) (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : Vertex bits v) :
    Frame bits records (meaning (PaperFrontWordFocus.program width bits v) c records).records := by
  have hf := focus_owner_frame bits v records state (PaperLinearPolicy.choose c records.length) hm hc hw hrow hv
  rw [PaperFrontWordFocus.program,meaning_charge,meaning_bind,read_meaning bits v records state.members c hm.members hw hv]
  exact hf

theorem focus_bound (bits v cell : Nat) (state : IndexedRefinement.State Nat)
    (hc : PaperOuterWordModel.Closed bits state) (hv : Vertex bits v)
    (he : (PaperRecordingFront.focus state v).value.1=some cell) : Cell bits cell := by
  cases ho : state.members.owner v with
  | none => simp only [PaperRecordingFront.focus,ho] at he;cases he
  | some old =>
    by_cases hguard : old=state.outer.next 0 ∧ old≠0
    · have h : old=cell := Option.some.inj (by simpa only [PaperRecordingFront.focus,ho,ite_eq_left hguard] using he)
      rw [←h]
      exact hc.members.owners v old (vertex_bound bits v hv) ho
    · simp only [PaperRecordingFront.focus,ho,ite_eq_right hguard] at he;cases he

end DynamicLexBFS.PaperRecordingWordFrame
