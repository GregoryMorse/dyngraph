module
public import PaperWholeSpaceOuterCallers
public import PaperWholeSpaceOuterSpliceProof

@[expose] public section

namespace DynamicLexBFS.PaperWholeSpaceOuterCallers
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperIndexedWordFrame PaperWordKeys PaperWholeSpaceListRelease

structure Owns (bits : Nat) (records : List Entry) (state : IndexedRefinement.State Nat)
    (order : List Nat) : Prop where
  represented : PaperOuterWordModel.Rep bits records state
  closed : PaperOuterWordModel.Closed bits state
  cells : PaperCellWordRange.Cells bits state.outer
  live : IndexedLinks.Rep state.outer 0 order
  supported : Owned bits 0 (0 :: order) records

theorem outer_key (bits : Nat) (back : Bool) (v : Nat) (hv : v<2^bits) :
    PaperMemberWordModel.Outer bits (pack bits (PaperIndexedWordModel.tag back) 0 v) := by
  cases back
  · exact Or.inl ⟨v, hv, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩

theorem support_frame (bits : Nat) (live : List Nat) (before after : List Entry)
    (hs : Owned bits 0 live before) (h : Keeps (PaperMemberWordModel.Outer bits) before after) :
    Owned bits 0 live after := by
  intro back v hv hnot
  rw [h _ (outer_key bits back v hv)]
  exact hs back v hv hnot

theorem release_keeps {width : Nat} (bits cell : Nat) (records : List Entry) (c : Cursor) (P : Nat → Prop)
    (hw : 2*bits+3≤width) (hc : cell<2^bits) (hP : Avoids bits 0 P) :
    Keeps P records (meaning (release width bits 0 cell) c records).records := by
  intro q hq
  have different (back : Bool) : q ≠ pack bits (PaperIndexedWordModel.tag back) 0 cell := by
    intro he
    exact hP back cell hc (he ▸ hq)
  rw [release_lookup bits 0 cell q c records hw (Nat.two_pow_pos bits) hc,
    ite_eq_right (different true), ite_eq_right (different false)]

theorem retire_keeps {width : Nat} (bits cell : Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (c : Cursor) (P : Nat → Prop)
    (hm : PaperIndexedWordModel.Rep bits 0 (some 0) records heap)
    (hc : PaperIndexedWordModel.Closed bits heap)
    (hw : 2*bits+3≤width) (hs : cell<2^bits) (hP : Avoids bits 0 P) :
    Keeps P records (meaning (retire width bits 0 (some 0) cell) c records).records := by
  let first := meaning (PaperIndexedWordProgram.unlink width bits 0 (some 0) cell) c records
  have hfirst := unlink_keeps bits 0 (some 0) records heap cell c P hm hc hw (Nat.two_pow_pos bits) hs hP
  have hlast := release_keeps bits cell first.records first.cursor P hw hs hP
  simpa only [retire, meaning_bind] using keeps_trans P records first.records _ hfirst hlast

theorem splice_keeps {width : Nat} (bits source fresh : Nat) (drop : Bool) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (c : Cursor) (P : Nat → Prop)
    (hm : PaperIndexedWordModel.Rep bits 0 (some 0) records heap)
    (hc : PaperIndexedWordModel.Closed bits heap)
    (hw : 2*bits+3≤width) (hs : source<2^bits) (hf : fresh<2^bits) (hP : Avoids bits 0 P) :
    Keeps P records (meaning (PaperWholeSpaceOuterSplice.program width bits source fresh drop) c records).records := by
  have hrow := Nat.two_pow_pos bits
  cases drop with
  | false =>
    exact program_keeps bits 0 (some 0) (.splice false) source fresh records heap c P hm hc hw hrow hs hf hP
  | true =>
    let first := meaning (PaperIndexedWordProgram.insertBefore width bits 0 (some 0) source fresh) c records
    have hfirst := insert_keeps bits 0 (some 0) records heap source fresh c P hm hc hw hrow hs hf hP
    have hr := PaperIndexedWordCompose.insert_correct bits 0 (some 0) records heap source fresh c hm hc hw hrow hs hf
    have hlast := retire_keeps bits source first.records (PaperRecordingLinks.insertBefore heap source fresh).value
      first.cursor P hr.1 hr.2.1 hw hs hP
    simpa only [PaperWholeSpaceOuterSplice.program, ite_true, meaning_charge, meaning_bind]
      using keeps_trans P records first.records _ hfirst hlast

theorem members_frame (bits : Nat) (before after : List Entry) (state : IndexedCells.State Nat)
    (hm : PaperMemberWordModel.Rep bits before state) (hrow : 1<2^bits)
    (h : ∀ field row, row<2^bits → (row ≠ 0 ∨ (field ≠ 4 ∧ field ≠ 5)) →
      Keeps (Region bits field row) before after) :
    PaperMemberWordModel.Rep bits after state := by
  refine ⟨?_, ?_⟩
  · intro dir v hv
    rw [h (PaperIndexedWordModel.tag dir) 1 hrow (Or.inl (by decide)) _ ⟨v, hv, rfl⟩]
    exact hm.links dir v hv
  · intro v hv
    rw [h 6 0 (Nat.two_pow_pos bits) (Or.inr ⟨by decide, by decide⟩) _ ⟨v, hv, rfl⟩]
    exact hm.owner v hv

theorem clear_cells (bits cell : Nat) (heap : IndexedLinks.Heap Nat) (h : PaperCellWordRange.Cells bits heap) :
    PaperCellWordRange.Cells bits (clearFields heap (some 0) cell) :=
  PaperCellWordRange.set_range bits _ _ true cell 0
    (PaperCellWordRange.set_range bits _ heap false cell 0 h (PaperCellWordRange.zero_cell bits))
    (PaperCellWordRange.zero_cell bits)

theorem empty_owns (bits : Nat) : Owns bits [] (IndexedSeed.empty : IndexedRefinement.State Nat) [] :=
  ⟨PaperOuterWordModel.empty_rep bits, PaperOuterWordModel.empty_closed bits, PaperCellWordRange.empty_cells bits,
    ⟨by simp, rfl, rfl⟩, empty_owned bits 0 [0]⟩

end DynamicLexBFS.PaperWholeSpaceOuterCallers
