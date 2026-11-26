module
public import PaperExtractionWordDomain

@[expose] public section

namespace DynamicLexBFS.PaperExtractionWordMembers
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperIndexedWordTransport
open PaperMemberWordModel PaperMemberWordLinks

def walk (width bits sent : Nat) : Nat → Sum Nat Nat → Program width (Option (List Nat))
  | 0,.inl cell => .halt (if cell=sent then some [] else none) 64
  | 0,.inr _ => .halt none 64
  | _+1,.inl cell => .halt (if cell=sent then some [] else none) 64
  | fuel+1,.inr v => bind (readNext width bits (vertexCode v)) (fun next =>
      bind (walk width bits sent fuel (decode next)) (fun tail => .halt (tail.map (v::·)) 64))

theorem walk_meaning {width : Nat} (bits sent fuel : Nat) (address : Sum Nat Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+4≤width) (hrow : 1<2^bits) (ha : encode address<2^bits) :
    let view := meaning (walk width bits sent fuel address) c records
    let out := PaperRecordingExtract.memberWalk state.links.next sent fuel address
    view.answer=out.value ∧ view.records=records ∧ view.words=out.words ∧ view.calls=out.requests := by
  induction fuel generalizing address c with
  | zero => cases address <;> exact ⟨rfl,rfl,rfl,rfl⟩
  | succ fuel ih =>
    cases address with
    | inl cell => exact ⟨rfl,rfl,rfl,rfl⟩
    | inr v =>
      have hr := next_meaning (width:=width) bits (Sum.inr v) records state c hm (by omega) hrow ha
      have hn := next_bound bits state (Sum.inr v) hc ha
      have ht := ih (state.links.next (.inr v)) (PaperLinearPolicy.choose c records.length) hn
      simp only [walk,vertexCode,IndexedCells.member,meaning_bind]
      rw [hr]
      simp only [decode_encode,meaning]
      refine ⟨?_,ht.2.1,?_,?_⟩
      · rw [ht.1]
        rfl
      · have he := ht.2.2.1
        change 0+((meaning (walk width bits sent fuel (state.links.next (.inr v))) (PaperLinearPolicy.choose c records.length) records).words+64)=
          (PaperRecordingExtract.memberWalk state.links.next sent fuel (state.links.next (.inr v))).words+64
        omega
      · have he := ht.2.2.2
        change 1+((meaning (walk width bits sent fuel (state.links.next (.inr v))) (PaperLinearPolicy.choose c records.length) records).calls+0)=
          (PaperRecordingExtract.memberWalk state.links.next sent fuel (state.links.next (.inr v))).requests+1
        omega

def read (width bits sent fuel : Nat) : Program width (Option (List Nat)) :=
  charge 64 (bind (readNext width bits (cellCode sent)) (fun next => walk width bits sent fuel (decode next)))

theorem read_meaning {width : Nat} (bits sent fuel : Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+4≤width) (hrow : 1<2^bits) (hs : Cell bits sent) :
    let view := meaning (read width bits sent fuel) c records
    let out := PaperRecordingExtract.memberRead state.links sent fuel
    view.answer=out.value ∧ view.records=records ∧ view.words=out.words ∧ view.calls=out.requests := by
  have hr := next_meaning (width:=width) bits (Sum.inl sent) records state c hm (by omega) hrow hs
  have ht := walk_meaning bits sent fuel (state.links.next (.inl sent)) records state (PaperLinearPolicy.choose c records.length)
    hm hc hw hrow (next_bound bits state (Sum.inl sent) hc hs)
  simp only [read,cellCode,IndexedCells.sentinel,meaning_charge,meaning_bind]
  rw [hr]
  simp only [decode_encode]
  refine ⟨ht.1,ht.2.1,?_,?_⟩
  · have he := ht.2.2.1
    change 0+(meaning (walk width bits sent fuel (state.links.next (.inl sent))) (PaperLinearPolicy.choose c records.length) records).words+64=
      (PaperRecordingExtract.memberWalk state.links.next sent fuel (state.links.next (.inl sent))).words+64
    omega
  · have he := ht.2.2.2
    change 1+(meaning (walk width bits sent fuel (state.links.next (.inl sent))) (PaperLinearPolicy.choose c records.length) records).calls=
      (PaperRecordingExtract.memberWalk state.links.next sent fuel (state.links.next (.inl sent))).requests+1
    omega

end DynamicLexBFS.PaperExtractionWordMembers
