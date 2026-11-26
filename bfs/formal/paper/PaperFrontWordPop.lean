module
public import PaperFrontWordRead

@[expose] public section

namespace DynamicLexBFS.PaperFrontWordPop
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperVerifierMeter
open PaperOuterWordModel PaperCellWordRange PaperFrontWordModel

def tail (width bits : Nat) : Option (Nat × Nat) → Program width (Option Nat)
  | none => .halt none 0
  | some (cell,v) =>
    bind (PaperMemberWordProgram.program width bits .erase v 0) (fun _ =>
      bind (PaperMemberWordEmpty.program width bits cell) (fun empty =>
        if empty then bind (outerProgram width bits .unlink cell cell) (fun _ => .halt (some v) 0)
        else .halt (some v) 0))

def program (width bits : Nat) := charge 64 (bind (PaperFrontWordRead.peek width bits) (tail width bits))

def tailSource (state : IndexedRefinement.State Nat) : Option (Nat × Nat) → Result (Option Nat × IndexedRefinement.State Nat)
  | none => ⟨(none,state),0,0⟩
  | some (cell,v) =>
    let erased := PaperRecordingCells.erase state.members v
    let empty := PaperRecordingCells.emptyCell erased.value cell
    if empty.value then
      let outer := PaperRecordingLinks.unlink state.outer cell
      ⟨(some v,⟨erased.value,outer.value⟩),erased.words+empty.words+outer.words,
        erased.requests+empty.requests+outer.requests⟩
    else ⟨(some v,⟨erased.value,state.outer⟩),erased.words+empty.words,erased.requests+empty.requests⟩

theorem source_guard (state : IndexedRefinement.State Nat) :
    PaperRecordingFront.pop state=
      let first := PaperRecordingFront.peek state
      let out := tailSource state first.value
      ⟨out.value,first.words+out.words+64,first.requests+out.requests⟩ := by
  cases hp : (PaperRecordingFront.peek state).value with
  | none => simp only [PaperRecordingFront.pop,tailSource,hp,Nat.add_zero]
  | some pair =>
    rcases pair with ⟨cell,v⟩
    cases he : (PaperRecordingCells.emptyCell (PaperRecordingCells.erase state.members v).value cell).value with
    | false =>
      simp only [PaperRecordingFront.pop,tailSource,hp,he,Bool.false_eq_true,ite_false]
      congr 1 <;> omega
    | true =>
      simp only [PaperRecordingFront.pop,tailSource,hp,he,ite_true]
      congr 1 <;> omega

theorem tail_correct {width : Nat} (bits : Nat) (found : Option (Nat × Nat)) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hr : Cells bits state.outer) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hcode : ∀ cell v,found=some (cell,v) → PaperMemberWordModel.Cell bits cell ∧ PaperMemberWordModel.Vertex bits v) :
    Matches bits (meaning (tail width bits found) c records) (tailSource state found) := by
  cases found with
  | none => exact pure_correct bits 0 none records state c hm hc hr
  | some pair =>
    rcases pair with ⟨cell,v⟩
    have hcv := hcode cell v rfl
    let erased := memberSource .erase state v 0
    let first := meaning (PaperMemberWordProgram.program width bits .erase v 0) c records
    have hf := member_correct bits .erase v 0 records state c hm hc hw hrow hcv.2 (zero_cell bits)
    have he := PaperMemberWordEmpty.meaning_correct bits cell first.records erased.value.members first.cursor
      hf.represented.members hw hrow hcv.1
    let lastCursor := PaperLinearPolicy.choose first.cursor first.records.length
    have ht : Matches bits
        (meaning ((fun empty => if empty then bind (outerProgram width bits .unlink cell cell) (fun _ => .halt (some v) 0)
          else .halt (some v) 0) (PaperRecordingCells.emptyCell erased.value.members cell).value) lastCursor first.records)
        (if (PaperRecordingCells.emptyCell erased.value.members cell).value then
          let out := outerSource .unlink erased.value cell cell
          ⟨(some v,out.value),out.words,out.requests⟩
         else ⟨(some v,erased.value),0,0⟩) := by
      cases hb : (PaperRecordingCells.emptyCell erased.value.members cell).value with
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        exact pure_correct bits 0 (some v) first.records erased.value lastCursor hf.represented hf.closed hr
      | true =>
        simp only [ite_true]
        have ho := outer_correct bits .unlink cell cell first.records erased.value lastCursor hf.represented hf.closed
          hw hrow (PaperMemberWordModel.cell_bound bits cell hcv.1) (PaperMemberWordModel.cell_bound bits cell hcv.1)
        exact unit_answer bits (some v) (outerProgram width bits .unlink cell cell) first.records lastCursor _ ho
          (source_cells bits .unlink state.outer cell cell hr hcv.1 hcv.1)
    have hs := read_prefix bits (PaperMemberWordEmpty.program width bits cell)
      (fun empty => if empty then bind (outerProgram width bits .unlink cell cell) (fun _ => .halt (some v) 0)
        else .halt (some v) 0) first.records first.cursor lastCursor
      (PaperRecordingCells.emptyCell erased.value.members cell).value 64 1 _ he ht
    have hout := unit_prefix bits (PaperMemberWordProgram.program width bits .erase v 0)
      (bind (PaperMemberWordEmpty.program width bits cell)
        (fun empty => if empty then bind (outerProgram width bits .unlink cell cell) (fun _ => .halt (some v) 0)
          else .halt (some v) 0)) records c erased _ hf hs
    cases hb : IndexedCells.emptyCell (PaperRecordingCells.erase state.members v).value cell with
    | false =>
      simpa only [tail,tailSource,erased,memberSource,PaperMemberWordProgram.source,
        hb,Bool.false_eq_true,ite_false,PaperRecordingCells.emptyCell,Nat.add_zero] using hout
    | true =>
      simpa only [tail,tailSource,erased,memberSource,PaperMemberWordProgram.source,
        hb,ite_true,PaperRecordingCells.emptyCell,outerSource,PaperIndexedWordCost.source,Nat.add_assoc] using hout

theorem program_correct {width : Nat} (bits : Nat) (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hr : Cells bits state.outer)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) :
    Matches bits (meaning (program width bits) c records) (PaperRecordingFront.pop state) := by
  have ht := tail_correct bits (PaperRecordingFront.peek state).value records state
    (PaperFrontWordRead.peekCursor state c records) hm hc hr hw hrow (PaperFrontWordRead.peek_codes bits state hc hr)
  have hs := read_prefix bits (PaperFrontWordRead.peek width bits) (tail width bits) records c _ _
    (PaperRecordingFront.peek state).words (PaperRecordingFront.peek state).requests _
    (PaperFrontWordRead.peek_meaning bits records state c hm hw hrow hr) ht
  have hout := charge_correct bits 64 (bind (PaperFrontWordRead.peek width bits) (tail width bits)) records c _ hs
  rw [source_guard]
  exact hout

theorem source_bounds (state : IndexedRefinement.State Nat) :
    (PaperRecordingFront.pop state).words≤1024 ∧ (PaperRecordingFront.pop state).requests≤32 := by
  have hp := PaperFrontWordRead.peek_bounds state
  cases hf : (PaperRecordingFront.peek state).value with
  | none => simp only [PaperRecordingFront.pop,hf];omega
  | some pair =>
    rcases pair with ⟨cell,v⟩
    have he := PaperMemberWordProgram.source_bounds .erase state.members v 0
    change (PaperRecordingCells.erase state.members v).words≤256 ∧ (PaperRecordingCells.erase state.members v).requests≤11 at he
    cases hb : IndexedCells.emptyCell (PaperRecordingCells.erase state.members v).value cell with
    | false => simp only [PaperRecordingFront.pop,hf,hb,Bool.false_eq_true,ite_false,PaperRecordingCells.emptyCell];omega
    | true => simp only [PaperRecordingFront.pop,hf,hb,ite_true,PaperRecordingCells.emptyCell,PaperRecordingLinks.unlink];omega

end DynamicLexBFS.PaperFrontWordPop
