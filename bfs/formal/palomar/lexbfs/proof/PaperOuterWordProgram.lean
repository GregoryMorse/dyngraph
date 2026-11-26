module
public import PaperOuterWordModel

@[expose] public section

namespace DynamicLexBFS.PaperOuterWordProgram
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperOuterWordModel

def split (width bits source fresh : Nat) (hits : List Nat) : Program width Unit :=
  charge 64 (bind (PaperMemberWordLoops.batch width bits false fresh hits) (fun _ =>
    bind (PaperMemberWordEmpty.program width bits source) (fun drop =>
      outerProgram width bits (.splice drop) source fresh)))

def appendCell (width bits target : Nat) (members : List Nat) : Program width Unit :=
  charge 64 (bind (PaperMemberWordLoops.batch width bits true target members) (fun _ =>
    outerProgram width bits .insert 0 target))

theorem batch_correct {width : Nat} (bits : Nat) (inserting : Bool) (target : Nat) (vs : List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : ∀ v,v∈vs → PaperMemberWordModel.Vertex bits v) (htarget : PaperMemberWordModel.Cell bits target) :
    Matches bits (meaning (PaperMemberWordLoops.batch width bits inserting target vs) c records)
      ⟨⟨(PaperMemberWordLoops.batchSource inserting target vs state.members).value,state.outer⟩,
        (PaperMemberWordLoops.batchSource inserting target vs state.members).words,
        (PaperMemberWordLoops.batchSource inserting target vs state.members).requests⟩ := by
  have hs := PaperMemberWordLoops.batch_correct bits inserting target vs records state.members c hm.members hc.members hw hrow hv htarget
  exact ⟨⟨hs.represented,outer_of_keeps bits records _ state.outer hm.outer hs.outer⟩,
    ⟨hs.closed,hc.outer⟩,hs.words,hs.calls⟩

theorem split_correct {width : Nat} (bits source fresh : Nat) (hits : List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : ∀ v,v∈hits → PaperMemberWordModel.Vertex bits v)
    (hs : PaperMemberWordModel.Cell bits source) (hf : PaperMemberWordModel.Cell bits fresh) :
    Matches bits (meaning (split width bits source fresh hits) c records) (PaperRecordingCells.split state source fresh hits) := by
  let moved := PaperRecordingCells.transfer fresh hits state.members
  let first := meaning (PaperMemberWordLoops.batch width bits false fresh hits) c records
  have hfirst := batch_correct bits false fresh hits records state c hm hc hw hrow hv hf
  rw [PaperMemberWordLoops.transfer_source] at hfirst
  have he := PaperMemberWordEmpty.meaning_correct bits source first.records moved.value first.cursor hfirst.represented.members hw hrow hs
  have hout := outer_correct bits (.splice (PaperRecordingCells.emptyCell moved.value source).value) source fresh
    first.records ⟨moved.value,state.outer⟩ (PaperLinearPolicy.choose first.cursor first.records.length)
    hfirst.represented hfirst.closed hw hrow (PaperMemberWordModel.cell_bound bits source hs) (PaperMemberWordModel.cell_bound bits fresh hf)
  simp only [split,meaning_charge,meaning_bind]
  rw [he]
  dsimp only
  refine ⟨hout.represented,hout.closed,?_,?_⟩
  · change first.words+(64+(meaning (outerProgram width bits (.splice (PaperRecordingCells.emptyCell moved.value source).value) source fresh)
        (PaperLinearPolicy.choose first.cursor first.records.length) first.records).words)+64=
      moved.words+64+(PaperRecordingLinks.splice state.outer source fresh (PaperRecordingCells.emptyCell moved.value source).value).words+64
    rw [hfirst.words,hout.words]
    dsimp only [outerSource,PaperIndexedWordCost.source,PaperRecordingLinks.splice,moved]
    omega
  · change first.calls+(1+(meaning (outerProgram width bits (.splice (PaperRecordingCells.emptyCell moved.value source).value) source fresh)
        (PaperLinearPolicy.choose first.cursor first.records.length) first.records).calls)=
      moved.requests+1+(PaperRecordingLinks.splice state.outer source fresh (PaperRecordingCells.emptyCell moved.value source).value).requests
    rw [hfirst.calls,hout.calls]
    dsimp only [outerSource,PaperIndexedWordCost.source,PaperRecordingLinks.splice,moved]
    omega

theorem append_correct {width : Nat} (bits target : Nat) (vs : List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : ∀ v,v∈vs → PaperMemberWordModel.Vertex bits v) (ht : PaperMemberWordModel.Cell bits target) :
    Matches bits (meaning (appendCell width bits target vs) c records) (PaperRecordingCells.appendCell state target vs) := by
  let seeded := PaperRecordingCells.insertMany target vs state.members
  let first := meaning (PaperMemberWordLoops.batch width bits true target vs) c records
  have hfirst := batch_correct bits true target vs records state c hm hc hw hrow hv ht
  rw [PaperMemberWordLoops.seeding_source] at hfirst
  have hout := outer_correct bits .insert 0 target first.records ⟨seeded.value,state.outer⟩ first.cursor
    hfirst.represented hfirst.closed hw hrow (Nat.two_pow_pos bits) (PaperMemberWordModel.cell_bound bits target ht)
  simp only [appendCell,meaning_charge,meaning_bind]
  refine ⟨hout.represented,hout.closed,?_,?_⟩
  · change first.words+(meaning (outerProgram width bits .insert 0 target) first.cursor first.records).words+64=
      seeded.words+(PaperRecordingLinks.insertBefore state.outer 0 target).words+64
    rw [hfirst.words,hout.words]
    rfl
  · change first.calls+(meaning (outerProgram width bits .insert 0 target) first.cursor first.records).calls=
      seeded.requests+(PaperRecordingLinks.insertBefore state.outer 0 target).requests
    rw [hfirst.calls,hout.calls]
    rfl

end DynamicLexBFS.PaperOuterWordProgram
