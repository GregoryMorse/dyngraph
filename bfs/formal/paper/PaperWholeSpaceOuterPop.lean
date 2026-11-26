module
public import PaperWholeSpaceOuterCallerFrame

@[expose] public section

namespace DynamicLexBFS.PaperWholeSpaceOuterCallers
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperWholeSpaceListRelease

theorem selected_front (state : IndexedRefinement.State Nat) (order : List Nat) (cell v : Nat)
    (hl : IndexedLinks.Rep state.outer 0 order)
    (hp : (PaperRecordingFront.peek state).value = some (cell, v)) :
    ∃ rest, order = cell :: rest := by
  have hfront : state.outer.next 0 ≠ 0 ∧ state.outer.next 0 = cell := by
    by_cases h : state.outer.next 0 = 0
    · simp only [PaperRecordingFront.peek, ite_eq_left h] at hp
      cases hp
    · simp only [PaperRecordingFront.peek, ite_eq_right h] at hp
      cases hn : state.members.links.next (IndexedCells.sentinel (state.outer.next 0)) with
      | inl q => rw [hn] at hp; cases hp
      | inr u => rw [hn] at hp; exact ⟨h, congrArg Prod.fst (Option.some.inj hp)⟩
  cases order with
  | nil => exact (hfront.1 hl.2.1).elim
  | cons next rest =>
    have hnext : state.outer.next 0 = next := hl.2.1.1
    exact ⟨rest, congrArg (fun a => a :: rest) (hnext.symm.trans hfront.2)⟩

theorem pop_correct {width : Nat} (bits : Nat) (records : List Entry) (state : IndexedRefinement.State Nat)
    (order : List Nat) (c : Cursor) (h : Owns bits records state order)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) :
    let out := meaning (pop width bits) c records
    let original := PaperRecordingFront.pop state
    let slot := dropped state
    out.answer = original.value.1 ∧
      Owns bits out.records (releasedState original.value.2 slot) (if slot.isSome then order.tail else order) ∧
      out.words = original.words + (if slot.isSome then 128 else 0) ∧
      out.calls = original.requests + (if slot.isSome then 2 else 0) := by
  dsimp only
  rw [pop, meaning_charge, meaning_bind,
    PaperFrontWordRead.peek_meaning bits records state c h.represented hw hrow h.cells]
  dsimp only
  let cursor := PaperFrontWordRead.peekCursor state c records
  cases hp : (PaperRecordingFront.peek state).value with
  | none =>
    simpa only [dropped, PaperRecordingFront.pop, hp, releasedState, popTail, meaning,
      Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_zero] using
      (show (none : Option Nat) = none ∧ Owns bits records state order ∧
        (PaperRecordingFront.peek state).words + 64 = (PaperRecordingFront.peek state).words + 64 ∧
        (PaperRecordingFront.peek state).requests = (PaperRecordingFront.peek state).requests from
        ⟨rfl, h, rfl, rfl⟩)
  | some found =>
    obtain ⟨cell, v⟩ := found
    obtain ⟨rest, hlist⟩ := selected_front state order cell v h.live hp
    subst order
    have codes := PaperFrontWordRead.peek_codes bits state h.closed h.cells cell v hp
    let erase := PaperMemberWordProgram.program width bits .erase v 0
    let e := meaning erase cursor records
    let erased := PaperRecordingCells.erase state.members v
    let test := PaperRecordingCells.emptyCell erased.value cell
    let lastCursor := PaperLinearPolicy.choose e.cursor e.records.length
    let front := PaperRecordingFront.peek state
    have he := PaperMemberWordCorrect.program_correct bits .erase v 0 records state.members cursor
      h.represented.members h.closed.members hw hrow codes.2 (PaperCellWordRange.zero_cell bits)
    have hmr : PaperMemberWordModel.Rep bits e.records erased.value := he.represented
    have hem : PaperMemberWordModel.Closed bits erased.value := he.closed
    have house := support_frame bits (0 :: cell :: rest) records e.records h.supported he.outer
    have houter := PaperOuterWordModel.outer_of_keeps bits records e.records state.outer h.represented.outer he.outer
    have guard := PaperMemberWordEmpty.meaning_correct bits cell e.records erased.value e.cursor hmr hw hrow codes.1
    have hew : e.words = erased.words := he.words
    have hec : e.calls = erased.requests := he.calls
    have htestw : test.words = 64 := rfl
    have htestc : test.requests = 1 := rfl
    have htotal :
        let last := meaning (finishPop width bits cell v test.value) lastCursor e.records
        meaning (popTail width bits (some (cell,v))) cursor records =
          ⟨last.answer, last.records, last.cursor, e.words + (64 + last.words), e.calls + (1 + last.calls)⟩ := by
      simp only [popTail, meaning_bind]
      rw [show meaning (PaperMemberWordEmpty.program width bits cell) e.cursor e.records =
        ⟨test.value, e.records, lastCursor, 64, 1⟩ from guard]
    rw [htotal]
    dsimp only
    cases hb : test.value with
    | false =>
      have hfalse : (PaperRecordingCells.emptyCell (PaperRecordingCells.erase state.members v).value cell).value = false := hb
      simp only [dropped, PaperRecordingFront.pop, hp, hfalse, Bool.false_eq_true, ite_false,
        releasedState, Option.isSome_none, finishPop, meaning, Nat.add_zero]
      refine ⟨True.intro, ⟨⟨hmr, houter⟩, ⟨hem, h.closed.outer⟩, h.cells, h.live, house⟩, ?_, ?_⟩
      · change front.words + (e.words + 64) + 64 = front.words + erased.words + test.words + 64
        omega
      · change front.requests + (e.calls + 1) = front.requests + erased.requests + test.requests
        omega
    | true =>
      have hs := PaperMemberWordModel.cell_bound bits cell codes.1
      have htrue : (PaperRecordingCells.emptyCell (PaperRecordingCells.erase state.members v).value cell).value = true := hb
      let final := meaning (retire width bits 0 (some 0) cell) lastCursor e.records
      let heap := (PaperRecordingLinks.unlink state.outer cell).value
      have ht := retire_correct bits 0 0 cell (some 0) [] rest e.records state.outer lastCursor
        houter h.closed.outer h.live house hw (Nat.two_pow_pos bits) hs (Nat.two_pow_pos bits)
      have hm := members_frame bits e.records final.records erased.value hmr hrow
        (fun field row hr hd => retire_keeps bits cell e.records state.outer lastCursor _
          houter h.closed.outer hw hs (PaperIndexedWordFrame.region_avoids bits 0 field row (Nat.two_pow_pos bits) hr hd))
      have range := clear_cells bits cell heap
        (PaperCellWordRange.unlink_range bits _ state.outer cell h.cells hs)
      have hwlast : final.words = 192 := ht.2.2.2.1
      have hclast : final.calls = 6 := ht.2.2.2.2
      simp only [dropped, PaperRecordingFront.pop, hp, htrue, ite_true, releasedState, Option.isSome_some,
        List.tail_cons, finishPop, meaning_bind, meaning, Nat.add_zero]
      refine ⟨True.intro, ⟨⟨hm, ht.1.1⟩, ⟨hem, ht.1.2⟩, range, ht.2.1, ht.2.2.1⟩, ?_, ?_⟩
      · change front.words + (e.words + (64 + final.words)) + 64 =
          front.words + erased.words + test.words + 64 + 64 + 128
        omega
      · change front.requests + (e.calls + (1 + final.calls)) =
          front.requests + erased.requests + test.requests + 4 + 2
        omega

end DynamicLexBFS.PaperWholeSpaceOuterCallers
