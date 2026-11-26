module
public import PaperWholeSpaceInitialSearchSeed

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Count the actual seed calls
separately from word work. The checked member client has at most eleven
requests per vertex and linking a populated row adds five. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open PaperHashBuckets PaperLinearCursor PaperBankProgram

theorem seed_rows_requests (rows : List (Nat × List Nat)) (state : IndexedRefinement.State Nat) :
    (PaperRecordingSeed.seedRows rows state).requests≤
      11*PaperRecordingStep.rowMass rows+5*rows.length := by
  induction rows generalizing state with
  | nil => exact Nat.le_refl _
  | cons pair rest ih =>
    obtain ⟨cell,vs⟩ := pair
    have members := (PaperMemberWordLoops.batch_bounds true cell vs state.members).2
    rw [PaperMemberWordLoops.seeding_source] at members
    have tail := ih (PaperRecordingCells.appendCell state cell vs).value
    have head : (PaperRecordingCells.appendCell state cell vs).requests≤11*vs.length+5 := by
      change (PaperRecordingCells.insertMany cell vs state.members).requests+5≤11*vs.length+5
      omega
    simp only [PaperRecordingSeed.seedRows,PaperRecordingStep.rowMass,List.map_cons,List.sum_cons,List.length_cons]
    unfold PaperRecordingStep.rowMass at tail
    omega

theorem seed_calls {width : Nat} (bits r : Nat) (V : List Nat) (input : Records) (control : Cursors)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (root : r ∈ V)
    (labels : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v) :
    (meaning (PaperInitialSearchSeed.program width bits r V)
      (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control)).calls≤128*(V.length+1) := by
  let residue := PaperRecordingSeed.erase r V
  let cut := PaperRecordingWordHeader.splitRoot residue.value
  let rows := PaperRecordingWordHeader.rows r residue.value
  let state := PaperRecordingWordHeader.state cut
  let first := PaperRequestProgram.meaning (PaperRecordingWordHeader.program width bits cut) (⟨0,0⟩ : Cursor) []
  have header := PaperRecordingWordHeader.program_correct (width:=width) bits cut ⟨0,0⟩ hw size
  have codes := PaperRecordingWordSeed.rows_bounded bits r residue.value size (labels r root)
    (fun v h => labels v (PaperRecordingWordSeed.erase_mem r V v h))
  have limit : residue.value.length≤V.length := (PaperRecordingSeed.erase_refines r V).2.2
  have mass : rows.length+PaperRecordingStep.rowMass rows≤residue.value.length+3 := by
    unfold rows
    rw [PaperRecordingWordHeader.rows_source,(PaperRecordingSeed.view_refines r residue.value).1]
    exact PaperRecordingSeed.view_rows r residue.value
  have actual := PaperRecordingWordSeed.seed_correct (width:=width) bits rows first.records state first.cursor
    header.1.represented header.1.closed hw size codes
  have rowCalls := seed_rows_requests rows state.partition
  have lastCalls : (PaperRequestProgram.meaning (PaperRecordingWordSeed.seedRows width bits rows)
      first.cursor first.records).calls≤11*(V.length+3) := by
    rw [actual.2.2.2]
    omega
  have firstCalls : first.calls≤64 := header.2.2
  simp only [PaperInitialSearchSeed.program,meaning_lift,PaperInitialSearchSeed.records,
    PaperInitialSearchSeed.cursors,PaperRecordingWordSeed.create,PaperRequestBind.meaning_charge,
    PaperRequestBind.meaning_bind,PaperRequestProgram.meaning]
  change first.calls+((PaperRequestProgram.meaning (PaperRecordingWordSeed.seedRows width bits rows)
    first.cursor first.records).calls+0)+1≤128*(V.length+1)
  omega

end DynamicLexBFS.PaperWholeSpaceInitialSearch
