module
public import PaperCellWordRange
public import PaperRecordingFront

@[expose] public section

namespace DynamicLexBFS.PaperFrontWordModel
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperVerifierMeter
open PaperOuterWordModel PaperCellWordRange

structure Matches {α : Type} (bits : Nat) (view : View α) (out : Result (α × IndexedRefinement.State Nat)) : Prop where
  answer : view.answer=out.value.1
  represented : Rep bits view.records out.value.2
  closed : Closed bits out.value.2
  cells : Cells bits out.value.2.outer
  words : view.words=out.words
  calls : view.calls=out.requests

theorem pure_correct {width : Nat} {α : Type} (bits words : Nat) (answer : α) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor) (hm : Rep bits records state)
    (hc : Closed bits state) (hr : Cells bits state.outer) :
    Matches bits (meaning (.halt answer words : Program width α) c records) ⟨(answer,state),words,0⟩ :=
  ⟨rfl,hm,hc,hr,rfl,rfl⟩

theorem charge_correct {width : Nat} {α : Type} (bits extra : Nat) (p : Program width α) (records : List Entry)
    (c : Cursor) (out : Result (α × IndexedRefinement.State Nat)) (hm : Matches bits (meaning p c records) out) :
    Matches bits (meaning (charge extra p) c records) ⟨out.value,out.words+extra,out.requests⟩ := by
  rw [meaning_charge]
  dsimp only
  exact ⟨hm.answer,hm.represented,hm.closed,hm.cells,by rw [hm.words],hm.calls⟩

theorem read_prefix {width : Nat} {α β : Type} (bits : Nat) (p : Program width β) (next : β → Program width α)
    (records : List Entry) (c cursor : Cursor) (answer : β) (words calls : Nat)
    (out : Result (α × IndexedRefinement.State Nat))
    (hr : meaning p c records=⟨answer,records,cursor,words,calls⟩)
    (hm : Matches bits (meaning (next answer) cursor records) out) :
    Matches bits (meaning (bind p next) c records) ⟨out.value,words+out.words,calls+out.requests⟩ := by
  rw [meaning_bind,hr]
  dsimp only
  exact ⟨hm.answer,hm.represented,hm.closed,hm.cells,by rw [hm.words],by rw [hm.calls]⟩

theorem unit_prefix {width : Nat} {α : Type} (bits : Nat) (p : Program width Unit) (next : Program width α)
    (records : List Entry) (c : Cursor) (first : Result (IndexedRefinement.State Nat))
    (out : Result (α × IndexedRefinement.State Nat))
    (hp : PaperOuterWordModel.Matches bits (meaning p c records) first)
    (hm : Matches bits (meaning next (meaning p c records).cursor (meaning p c records).records) out) :
    Matches bits (meaning (bind p (fun _ => next)) c records)
      ⟨out.value,first.words+out.words,first.requests+out.requests⟩ := by
  rw [meaning_bind]
  dsimp only
  exact ⟨hm.answer,hm.represented,hm.closed,hm.cells,by rw [hp.words,hm.words],by rw [hp.calls,hm.calls]⟩

theorem unit_answer {width : Nat} {α : Type} (bits : Nat) (answer : α) (p : Program width Unit)
    (records : List Entry) (c : Cursor) (out : Result (IndexedRefinement.State Nat))
    (hp : PaperOuterWordModel.Matches bits (meaning p c records) out) (hr : Cells bits out.value.outer) :
    Matches bits (meaning (bind p (fun _ => .halt answer 0)) c records) ⟨(answer,out.value),out.words,out.requests⟩ := by
  have ht := pure_correct (width:=width) bits 0 answer (meaning p c records).records out.value
    (meaning p c records).cursor hp.represented hp.closed hr
  simpa only [Nat.add_zero] using unit_prefix bits p (.halt answer 0) records c out _ hp ht

def memberSource (op : PaperMemberWordProgram.Op) (state : IndexedRefinement.State Nat) (v target : Nat) :
    Result (IndexedRefinement.State Nat) :=
  let out := PaperMemberWordProgram.source op state.members v target
  ⟨⟨out.value,state.outer⟩,out.words,out.requests⟩

theorem member_correct {width : Nat} (bits : Nat) (op : PaperMemberWordProgram.Op) (v target : Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : PaperMemberWordModel.Vertex bits v) (ht : PaperMemberWordModel.Cell bits target) :
    PaperOuterWordModel.Matches bits (meaning (PaperMemberWordProgram.program width bits op v target) c records)
      (memberSource op state v target) := by
  have hs := PaperMemberWordCorrect.program_correct bits op v target records state.members c hm.members hc.members hw hrow hv ht
  exact ⟨⟨hs.represented,outer_of_keeps bits records _ state.outer hm.outer hs.outer⟩,
    ⟨hs.closed,hc.outer⟩,hs.words,hs.calls⟩

end DynamicLexBFS.PaperFrontWordModel
