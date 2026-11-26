module
public import PaperWholeSpaceOuterCallerFrame

@[expose] public section

namespace DynamicLexBFS.PaperWholeSpaceOuterCallers
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperIndexedWordFrame PaperWholeSpaceListRelease

theorem pop_records {width : Nat} (bits : Nat) (records : List Entry) (state : IndexedRefinement.State Nat)
    (c : Cursor) (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hr : PaperCellWordRange.Cells bits state.outer) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (P : Nat → Prop) (hP : Avoids bits 0 P) :
    Keeps P (meaning (PaperFrontWordPop.program width bits) c records).records
      (meaning (pop width bits) c records).records := by
  rw [pop, PaperFrontWordPop.program]
  simp only [meaning_charge, meaning_bind, PaperFrontWordRead.peek_meaning bits records state c hm hw hrow hr]
  cases hp : (PaperRecordingFront.peek state).value with
  | none => exact keeps_refl P records
  | some found =>
    obtain ⟨cell,v⟩ := found
    have codes := PaperFrontWordRead.peek_codes bits state hc hr cell v hp
    let cursor := PaperFrontWordRead.peekCursor state c records
    let erase := PaperMemberWordProgram.program width bits .erase v 0
    let first := meaning erase cursor records
    let erased := (PaperRecordingCells.erase state.members v).value
    let start := PaperLinearPolicy.choose first.cursor first.records.length
    have he := PaperMemberWordCorrect.program_correct bits .erase v 0 records state.members cursor
      hm.members hc.members hw hrow codes.2 (PaperCellWordRange.zero_cell bits)
    have he' : PaperMemberWordModel.Rep bits first.records erased := he.represented
    simp only [popTail, PaperFrontWordPop.tail, meaning_bind]
    rw [PaperMemberWordEmpty.meaning_correct bits cell first.records erased first.cursor he' hw hrow codes.1]
    dsimp only
    cases hb : (PaperRecordingCells.emptyCell erased cell).value with
    | false =>
      simp only [finishPop, Bool.false_eq_true, ite_false, meaning]
      exact keeps_refl P first.records
    | true =>
      let raw := meaning (PaperIndexedWordProgram.unlink width bits 0 (some 0) cell) start first.records
      have hf := release_keeps bits cell raw.records raw.cursor P hw
        (PaperMemberWordModel.cell_bound bits cell codes.1) hP
      simp only [finishPop, ite_true, meaning_bind, retire, meaning,
        PaperOuterWordModel.outerProgram, PaperIndexedWordCost.program]
      exact hf

theorem splice_records {width : Nat} (bits source fresh : Nat) (drop : Bool) (records : List Entry)
    (c : Cursor) (hw : 2*bits+3≤width) (hs : source<2^bits) (P : Nat → Prop) (hP : Avoids bits 0 P) :
    Keeps P (meaning (PaperOuterWordModel.outerProgram width bits (.splice drop) source fresh) c records).records
      (meaning (PaperWholeSpaceOuterSplice.program width bits source fresh drop) c records).records := by
  cases drop with
  | false => exact keeps_refl P _
  | true =>
    let a := meaning (PaperIndexedWordProgram.insertBefore width bits 0 (some 0) source fresh) c records
    let b := meaning (PaperIndexedWordProgram.unlink width bits 0 (some 0) source) a.cursor a.records
    have hf := release_keeps bits source b.records b.cursor P hw hs hP
    simpa only [PaperOuterWordModel.outerProgram, PaperIndexedWordCost.program, PaperIndexedWordCompose.splice,
      PaperWholeSpaceOuterSplice.program, ite_true, meaning_charge, meaning_bind, retire] using hf

theorem split_records {width : Nat} (bits source fresh : Nat) (hits : List Nat) (records : List Entry)
    (c : Cursor) (hw : 2*bits+3≤width) (hs : source<2^bits) (P : Nat → Prop) (hP : Avoids bits 0 P) :
    Keeps P (meaning (PaperOuterWordProgram.split width bits source fresh hits) c records).records
      (meaning (split width bits source fresh hits) c records).records := by
  let a := meaning (PaperMemberWordLoops.batch width bits false fresh hits) c records
  let b := meaning (PaperMemberWordEmpty.program width bits source) a.cursor a.records
  have h := splice_records bits source fresh b.answer b.records b.cursor hw hs P hP
  simpa only [PaperOuterWordProgram.split, split, meaning_charge, meaning_bind] using h

theorem pop_certificate_frame {width : Nat} (bits : Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hr : PaperCellWordRange.Cells bits state.outer) (hw : 2*bits+3≤width) (hrow : 1<2^bits) :
    PaperMachineFrame.Frame bits records (meaning (pop width bits) c records).records :=
  keeps_trans _ records _ _ (PaperMachineFrame.pop_frame bits records state c hm hc hr hw hrow)
    (pop_records bits records state c hm hc hr hw hrow _ (PaperMachineFrame.tagged_avoids bits 0 (Nat.two_pow_pos bits)))

theorem split_certificate_frame {width : Nat} (bits source fresh : Nat) (hits : List Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : ∀ v ∈ hits, PaperMemberWordModel.Vertex bits v)
    (hs : PaperMemberWordModel.Cell bits source) (hf : PaperMemberWordModel.Cell bits fresh) :
    PaperMachineFrame.Frame bits records (meaning (split width bits source fresh hits) c records).records :=
  keeps_trans _ records _ _ (PaperMachineFrame.split_frame bits source fresh hits records state c hm hc hw hrow hv hs hf)
    (split_records bits source fresh hits records c hw (PaperMemberWordModel.cell_bound bits source hs) _
      (PaperMachineFrame.tagged_avoids bits 0 (Nat.two_pow_pos bits)))

end DynamicLexBFS.PaperWholeSpaceOuterCallers
