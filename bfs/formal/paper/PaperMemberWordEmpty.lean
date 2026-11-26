module
public import PaperMemberWordLinks

@[expose] public section

namespace DynamicLexBFS.PaperMemberWordEmpty
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperIndexedWordTransport
open PaperMemberWordModel PaperMemberWordLinks

def program (width bits target : Nat) : Program width Bool :=
  charge 64 (bind (readNext width bits (cellCode target)) (fun p => .halt (decide (p=cellCode target)) 0))

theorem meaning_correct {width : Nat} (bits target : Nat) (records : List Entry) (state : IndexedCells.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hw : 2*bits+3≤width) (hrow : 1<2^bits) (htarget : Cell bits target) :
    meaning (program width bits target) c records=
      ⟨(PaperRecordingCells.emptyCell state target).value,records,PaperLinearPolicy.choose c records.length,64,1⟩ := by
  let a := IndexedCells.sentinel (α:=Nat) target
  have he : (encode (state.links.next a)=encode a) ↔ state.links.next a=a := by
    constructor
    · intro hh
      have hd := congrArg decode hh
      simpa only [decode_encode] using hd
    · exact congrArg encode
  dsimp only [a] at he
  simp only [program,cellCode,meaning_charge,meaning_bind]
  rw [next_meaning bits (IndexedCells.sentinel (α:=Nat) target) records state c hm hw hrow htarget]
  simp only [meaning]
  simp only [PaperRecordingCells.emptyCell,IndexedCells.emptyCell,he]

end DynamicLexBFS.PaperMemberWordEmpty
