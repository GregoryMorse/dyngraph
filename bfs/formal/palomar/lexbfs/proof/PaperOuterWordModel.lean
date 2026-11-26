module
public import PaperMemberWordCost

@[expose] public section

namespace DynamicLexBFS.PaperOuterWordModel
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperIndexedWordFrame
open PaperIndexedWordTransport PaperMemberWordModel

structure Rep (bits : Nat) (records : List Entry) (state : IndexedRefinement.State Nat) : Prop where
  members : PaperMemberWordModel.Rep bits records state.members
  outer : PaperIndexedWordModel.Rep bits 0 (some 0) records state.outer

structure Closed (bits : Nat) (state : IndexedRefinement.State Nat) : Prop where
  members : PaperMemberWordModel.Closed bits state.members
  outer : PaperIndexedWordModel.Closed bits state.outer

structure Words (width bits : Nat) (state : IndexedRefinement.State Nat) : Prop where
  members : PaperMemberWordModel.Words width bits state.members
  outer : PaperIndexedWordModel.WordDomain width bits 0 (some 0) state.outer

structure Matches (bits : Nat) (view : View Unit) (out : PaperVerifierMeter.Result (IndexedRefinement.State Nat)) : Prop where
  represented : Rep bits view.records out.value
  closed : Closed bits out.value
  words : view.words=out.words
  calls : view.calls=out.requests

theorem empty_rep (bits : Nat) : Rep bits [] (IndexedSeed.empty : IndexedRefinement.State Nat) :=
  ⟨PaperMemberWordModel.empty_rep bits,PaperIndexedWordModel.empty_rep bits 0 (some 0)⟩

theorem empty_closed (bits : Nat) : Closed bits (IndexedSeed.empty : IndexedRefinement.State Nat) :=
  ⟨PaperMemberWordModel.empty_closed bits,PaperIndexedWordModel.empty_closed bits (some 0) (by intro n he;cases he;exact Nat.two_pow_pos bits)⟩

theorem word_domain (width bits : Nat) (state : IndexedRefinement.State Nat) (hw : 2*bits+3≤width)
    (hrow : 1<2^bits) (hc : Closed bits state) : Words width bits state := by
  exact ⟨PaperMemberWordModel.word_domain width bits state.members hw hrow hc.members,
    PaperIndexedWordModel.word_domain width bits 0 (some 0) state.outer hw (Nat.two_pow_pos bits)
      (by intro n he;cases he;exact Nat.two_pow_pos bits) hc.outer⟩

theorem outer_of_keeps (bits : Nat) (before after : List Entry) (heap : IndexedLinks.Heap Nat)
    (hm : PaperIndexedWordModel.Rep bits 0 (some 0) before heap)
    (hk : Keeps (Outer bits) before after) : PaperIndexedWordModel.Rep bits 0 (some 0) after heap := by
  intro dir v hv
  have hq : Outer bits (PaperWordKeys.pack bits (PaperIndexedWordModel.tag dir) 0 v) := by
    cases dir with
    | false => exact Or.inl ⟨v,hv,rfl⟩
    | true => exact Or.inr ⟨v,hv,rfl⟩
  rw [hk _ hq]
  exact hm dir v hv

def outerProgram (width bits : Nat) (op : PaperIndexedWordCost.Op) (a b : Nat) : Program width Unit :=
  PaperIndexedWordCost.program width bits 0 (some 0) op a b

def outerSource (op : PaperIndexedWordCost.Op) (state : IndexedRefinement.State Nat) (a b : Nat) :=
  let out := PaperIndexedWordCost.source op state.outer a b
  (⟨⟨state.members,out.value⟩,out.words,out.requests⟩ : PaperVerifierMeter.Result (IndexedRefinement.State Nat))

theorem members_frame {width : Nat} (bits : Nat) (op : PaperIndexedWordCost.Op) (a b : Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width)
    (hrow : 1<2^bits) (ha : a<2^bits) (hb : b<2^bits) :
    PaperMemberWordModel.Rep bits (meaning (outerProgram width bits op a b) c records).records state.members := by
  have hk (field row : Nat) (hr : row<2^bits) (hd : row≠0 ∨ (field≠4 ∧ field≠5)) :=
    PaperIndexedWordFrame.program_keeps bits 0 (some 0) op a b records state.outer c (Region bits field row)
      hm.outer hc.outer hw (Nat.two_pow_pos bits) ha hb
      (region_avoids bits 0 field row (Nat.two_pow_pos bits) hr hd)
  unfold outerProgram
  refine ⟨?_,?_⟩
  · intro dir v hv
    rw [hk (PaperIndexedWordModel.tag dir) 1 hrow (Or.inl (by decide)) _ ⟨v,hv,rfl⟩]
    exact hm.members.links dir v hv
  · intro v hv
    rw [hk 6 0 (Nat.two_pow_pos bits) (Or.inr ⟨by decide,by decide⟩) _ ⟨v,hv,rfl⟩]
    exact hm.members.owner v hv

theorem outer_correct {width : Nat} (bits : Nat) (op : PaperIndexedWordCost.Op) (a b : Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width)
    (hrow : 1<2^bits) (ha : a<2^bits) (hb : b<2^bits) :
    Matches bits (meaning (outerProgram width bits op a b) c records) (outerSource op state a b) := by
  have ho := PaperIndexedWordCost.program_correct bits 0 (some 0) op a b records state.outer c hm.outer hc.outer hw (Nat.two_pow_pos bits) ha hb
  exact ⟨⟨members_frame bits op a b records state c hm hc hw hrow ha hb,ho.1⟩,
    ⟨hc.members,ho.2.1⟩,ho.2.2.1,ho.2.2.2⟩

end DynamicLexBFS.PaperOuterWordModel
