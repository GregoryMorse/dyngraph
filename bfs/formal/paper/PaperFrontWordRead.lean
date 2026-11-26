module
public import PaperFrontWordModel

@[expose] public section

namespace DynamicLexBFS.PaperFrontWordRead
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperOuterWordModel PaperCellWordRange PaperIndexedWordTransport PaperMemberWordModel

def front (width bits : Nat) := PaperIndexedWordProgram.read width bits 0 (some 0) false 0

theorem front_meaning {width : Nat} (bits : Nat) (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hw : 2*bits+3≤width) :
    meaning (front width bits) c records=⟨state.outer.next 0,records,PaperLinearPolicy.choose c records.length,0,1⟩ :=
  PaperIndexedWordProgram.read_meaning bits 0 (some 0) records state.outer false 0 c hm.outer hw
    (Nat.two_pow_pos bits) (Nat.two_pow_pos bits)

def peek (width bits : Nat) : Program width (Option (Nat × Nat)) :=
  charge 64 (bind (front width bits) (fun cell =>
    if cell=0 then .halt none 0 else
      bind (PaperMemberWordLinks.readNext width bits (cellCode cell)) (fun address =>
        .halt (match decode address with | .inl _ => none | .inr v => some (cell,v)) 0)))

def peekCursor (state : IndexedRefinement.State Nat) (c : Cursor) (records : List Entry) :=
  let first := PaperLinearPolicy.choose c records.length
  if state.outer.next 0=0 then first else PaperLinearPolicy.choose first records.length

theorem front_cell (bits : Nat) (state : IndexedRefinement.State Nat) (hr : Cells bits state.outer) :
    Cell bits (state.outer.next 0) := hr false 0 (Nat.two_pow_pos bits)

theorem peek_meaning {width : Nat} (bits : Nat) (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hr : Cells bits state.outer) :
    meaning (peek width bits) c records=
      ⟨(PaperRecordingFront.peek state).value,records,peekCursor state c records,
        (PaperRecordingFront.peek state).words,(PaperRecordingFront.peek state).requests⟩ := by
  simp only [peek,cellCode,meaning_charge,meaning_bind,front_meaning bits records state c hm hw]
  by_cases hz : state.outer.next 0=0
  · simp only [ite_eq_left hz,meaning,PaperRecordingFront.peek,peekCursor]
  · simp only [ite_eq_right hz,meaning_bind]
    rw [PaperMemberWordLinks.next_meaning bits (IndexedCells.sentinel (α:=Nat) (state.outer.next 0)) records state.members
      (PaperLinearPolicy.choose c records.length) hm.members hw hrow (front_cell bits state hr)]
    simp only [meaning,decode_encode,PaperRecordingFront.peek,ite_eq_right hz,peekCursor]
    cases state.members.links.next (IndexedCells.sentinel (state.outer.next 0)) <;> rfl

theorem peek_bounds (state : IndexedRefinement.State Nat) :
    (PaperRecordingFront.peek state).words=64 ∧ (PaperRecordingFront.peek state).requests≤2 := by
  by_cases hz : state.outer.next 0=0
  · simp only [PaperRecordingFront.peek,ite_eq_left hz];decide
  · cases hp : state.members.links.next (IndexedCells.sentinel (state.outer.next 0)) <;>
      simp only [PaperRecordingFront.peek,ite_eq_right hz,hp] <;> decide

theorem peek_codes (bits : Nat) (state : IndexedRefinement.State Nat) (hc : PaperOuterWordModel.Closed bits state)
    (hr : Cells bits state.outer) (cell v : Nat) (he : (PaperRecordingFront.peek state).value=some (cell,v)) :
    Cell bits cell ∧ Vertex bits v := by
  have hb := front_cell bits state hr
  have hp := PaperMemberWordLinks.next_bound bits state.members (IndexedCells.sentinel (α:=Nat) (state.outer.next 0)) hc.members hb
  by_cases hz : state.outer.next 0=0
  · simp only [PaperRecordingFront.peek,ite_eq_left hz] at he;cases he
  · simp only [PaperRecordingFront.peek,ite_eq_right hz] at he
    cases hn : state.members.links.next (IndexedCells.sentinel (state.outer.next 0)) with
    | inl q => simp only [hn] at he;cases he
    | inr u =>
      simp only [hn] at he
      have hh := Option.some.inj he
      cases hh
      rw [hn] at hp
      exact ⟨hb,hp⟩

end DynamicLexBFS.PaperFrontWordRead
