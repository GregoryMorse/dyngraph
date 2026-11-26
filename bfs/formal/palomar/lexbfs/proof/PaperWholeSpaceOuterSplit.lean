module
public import PaperWholeSpaceOuterPop

@[expose] public section

namespace DynamicLexBFS.PaperWholeSpaceOuterCallers
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperWholeSpaceListRelease PaperIndexedWordFrame

theorem split_correct {width : Nat} (bits source fresh : Nat) (hits pre post : List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (h : Owns bits records state (pre ++ source :: post))
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : ∀ v ∈ hits, PaperMemberWordModel.Vertex bits v)
    (hs : PaperMemberWordModel.Cell bits source) (hf : PaperMemberWordModel.Cell bits fresh)
    (hnew : fresh ∉ 0 :: (pre ++ source :: post)) :
    let out := meaning (split width bits source fresh hits) c records
    let original := PaperRecordingCells.split state source fresh hits
    let drop := splitDrops state source fresh hits
    Owns bits out.records (releasedState original.value (if drop then some source else none))
      (pre ++ fresh :: (if drop then post else source :: post)) ∧
      out.words = original.words + (if drop then 128 else 0) ∧
      out.calls = original.requests + (if drop then 2 else 0) := by
  let moved := PaperRecordingCells.transfer fresh hits state.members
  let transfer := PaperMemberWordLoops.batch width bits false fresh hits
  let first := meaning transfer c records
  let test := PaperRecordingCells.emptyCell moved.value source
  let drop := splitDrops state source fresh hits
  let cursor := PaperLinearPolicy.choose first.cursor first.records.length
  let next := meaning (PaperWholeSpaceOuterSplice.program width bits source fresh drop) cursor first.records
  have hfirst := PaperMemberWordLoops.batch_correct bits false fresh hits records state.members c
    h.represented.members h.closed.members hw hrow hv hf
  rw [PaperMemberWordLoops.transfer_source] at hfirst
  have hm : PaperMemberWordModel.Rep bits first.records moved.value := hfirst.represented
  have hmr := PaperOuterWordModel.outer_of_keeps bits records first.records state.outer
    h.represented.outer hfirst.outer
  have hown := support_frame bits (0 :: (pre ++ source :: post)) records first.records h.supported hfirst.outer
  have hsb := PaperMemberWordModel.cell_bound bits source hs
  have hfb := PaperMemberWordModel.cell_bound bits fresh hf
  have hd : meaning (PaperMemberWordEmpty.program width bits source) first.cursor first.records =
      ⟨drop, first.records, cursor, 64, 1⟩ :=
    PaperMemberWordEmpty.meaning_correct bits source first.records moved.value first.cursor hm hw hrow hs
  have hnext := PaperWholeSpaceOuterSplice.correct bits source fresh pre post drop first.records state.outer cursor
    hmr h.closed.outer h.live hown hw hsb hfb hnew
  have hmembers := members_frame bits first.records next.records moved.value hm hrow
    (fun field row hr hsep => splice_keeps bits source fresh drop first.records state.outer cursor _
      hmr h.closed.outer hw hsb hfb (region_avoids bits 0 field row (Nat.two_pow_pos bits) hr hsep))
  have hview : meaning (split width bits source fresh hits) c records =
      ⟨next.answer, next.records, next.cursor, first.words + (64 + next.words) + 64,
        first.calls + (1 + next.calls)⟩ := by
    simp only [split, meaning_charge, meaning_bind]
    rw [show meaning (PaperMemberWordEmpty.program width bits source) first.cursor first.records =
      ⟨drop, first.records, cursor, 64, 1⟩ from hd]
  let raw := PaperRecordingCells.split state source fresh hits
  let final := releasedState raw.value (if drop then some source else none)
  have houter : final.outer = PaperWholeSpaceOuterSplice.heap state.outer source fresh drop := by
    change (releasedState ⟨moved.value, (PaperRecordingLinks.splice state.outer source fresh drop).value⟩
      (if drop then some source else none)).outer = _
    cases drop <;> rfl
  have hmem : final.members = moved.value := by
    change (releasedState ⟨moved.value, (PaperRecordingLinks.splice state.outer source fresh drop).value⟩
      (if drop then some source else none)).members = _
    cases drop <;> rfl
  have hcells : PaperCellWordRange.Cells bits final.outer := by
    have range (flag : Bool) :
        PaperCellWordRange.Cells bits (PaperRecordingLinks.splice state.outer source fresh flag).value := by
      cases flag
      · exact PaperCellWordRange.source_cells bits (.splice false) state.outer source fresh h.cells hs hf
      · exact PaperCellWordRange.source_cells bits (.splice true) state.outer source fresh h.cells hs hf
    rw [houter]
    cases drop with
    | false => exact range false
    | true => exact clear_cells bits source _ (range true)
  have hwfirst : first.words = moved.words := hfirst.words
  have hcfirst : first.calls = moved.requests := hfirst.calls
  have hwnext : next.words = (if drop then 320 else 128) := hnext.2.2.2.1
  have hcnext : next.calls = (if drop then 11 else 5) := hnext.2.2.2.2
  dsimp only
  rw [hview]
  change Owns bits next.records final (pre ++ fresh :: (if drop then post else source :: post)) ∧
    first.words + (64 + next.words) + 64 = raw.words + (if drop then 128 else 0) ∧
    first.calls + (1 + next.calls) = raw.requests + (if drop then 2 else 0)
  refine ⟨⟨⟨hmem.symm ▸ hmembers, houter.symm ▸ hnext.1.1⟩,
     ⟨hmem.symm ▸ hfirst.closed, houter.symm ▸ hnext.1.2⟩,
     hcells, houter.symm ▸ hnext.2.1, hnext.2.2.1⟩, ?_, ?_⟩
  · rw [hwfirst, hwnext]
    change moved.words + (64 + (if drop then 320 else 128)) + 64 =
      moved.words + 64 + (PaperRecordingLinks.splice state.outer source fresh drop).words + 64 +
        (if drop then 128 else 0)
    cases drop <;>
      simp only [PaperRecordingLinks.splice, PaperRecordingLinks.insertBefore, PaperRecordingLinks.unlink,
        Bool.false_eq_true, ite_false, ite_true] <;> omega
  · rw [hcfirst, hcnext]
    change moved.requests + (1 + (if drop then 11 else 5)) =
      moved.requests + 1 + (PaperRecordingLinks.splice state.outer source fresh drop).requests +
        (if drop then 2 else 0)
    cases drop <;>
      simp only [PaperRecordingLinks.splice, PaperRecordingLinks.insertBefore, PaperRecordingLinks.unlink,
        Bool.false_eq_true, ite_false, ite_true] <;> omega

end DynamicLexBFS.PaperWholeSpaceOuterCallers
