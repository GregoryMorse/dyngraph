module
public import PaperWholeSpaceOuterSplit

@[expose] public section

namespace DynamicLexBFS.PaperWholeSpaceOuterCallers
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperWholeSpaceListRelease

theorem append_owns {width : Nat} (bits target : Nat) (vertices order : List Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor) (h : Owns bits records state order)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hv : ∀ v ∈ vertices, PaperMemberWordModel.Vertex bits v) (ht : PaperMemberWordModel.Cell bits target)
    (hnew : target ∉ 0 :: order) :
    Owns bits (meaning (PaperOuterWordProgram.appendCell width bits target vertices) c records).records
      (PaperRecordingCells.appendCell state target vertices).value (order ++ [target]) := by
  let first := meaning (PaperMemberWordLoops.batch width bits true target vertices) c records
  have hbatch := PaperMemberWordLoops.batch_correct bits true target vertices records state.members c
    h.represented.members h.closed.members hw hrow hv ht
  have hs := support_frame bits (0 :: order) records first.records h.supported hbatch.outer
  have hm := PaperOuterWordModel.outer_of_keeps bits records first.records state.outer h.represented.outer hbatch.outer
  have hoff := insert_owned bits 0 0 target (some 0) order [] first.records state.outer first.cursor
    hm h.closed.outer (by simpa only [List.append_nil] using h.live)
    (by simpa only [List.append_nil] using hs) hw (Nat.two_pow_pos bits) (Nat.two_pow_pos bits)
    (PaperMemberWordModel.cell_bound bits target ht)
  have hl := IndexedLinks.insert_rep state.outer 0 target order []
    (by simpa only [List.append_nil] using h.live) (by simpa only [List.append_nil] using hnew)
  have hcorrect := PaperOuterWordProgram.append_correct bits target vertices records state c
    h.represented h.closed hw hrow hv ht
  refine ⟨hcorrect.represented, hcorrect.closed,
    PaperCellWordRange.append_cells bits target vertices state h.cells ht, hl, ?_⟩
  simpa only [PaperOuterWordProgram.appendCell, PaperOuterWordModel.outerProgram, PaperIndexedWordCost.program,
    meaning_charge, meaning_bind, List.headD, first] using hoff

theorem seed_owns {width : Nat} (bits : Nat) (rows : List (Nat × List Nat)) (order : List Nat)
    (records : List Entry) (old : CertificateMachine.State Nat) (c : Cursor)
    (h : Owns bits records old.partition order) (hw : 2*bits+3≤width) (hrow : 1<2^bits)
    (hr : ∀ row ∈ rows, PaperMemberWordModel.Cell bits row.1 ∧
      ∀ v ∈ row.2, PaperMemberWordModel.Vertex bits v)
    (hn : (0 :: (order ++ rows.map Prod.fst)).Nodup) :
    Owns bits (meaning (PaperRecordingWordSeed.seedRows width bits rows) c records).records
      (PaperRecordingWordSeed.seeded rows old).partition (order ++ rows.map Prod.fst) := by
  induction rows generalizing order records old c with
  | nil =>
    simpa only [PaperRecordingWordSeed.seedRows, meaning, List.map_nil, List.append_nil,
      PaperRecordingWordSeed.seeded, PaperMachineWord.withPart, PaperRecordingSeed.seedRows] using h
  | cons pair rows ih =>
    obtain ⟨cell, vertices⟩ := pair
    let inserted := PaperRecordingCells.appendCell old.partition cell vertices
    let first := meaning (PaperOuterWordProgram.appendCell width bits cell vertices) c records
    have hd : ((0 :: order) ++ cell :: rows.map Prod.fst).Nodup := hn
    have hfresh : cell ∉ 0 :: order :=
      fun hmem => (List.nodup_append.mp hd).2.2 cell hmem cell (by simp) rfl
    have codes := hr (cell, vertices) List.mem_cons_self
    have hfirst := append_owns bits cell vertices order records old.partition c h hw hrow codes.2 codes.1 hfresh
    have hnext : (0 :: ((order ++ [cell]) ++ rows.map Prod.fst)).Nodup := by
      simpa only [List.append_assoc, List.singleton_append, List.map_cons] using hn
    have hlast := ih (order ++ [cell]) first.records (PaperMachineWord.withPart old inserted.value)
      first.cursor hfirst (fun q hq => hr q (List.mem_cons_of_mem _ hq)) hnext
    simpa only [PaperRecordingWordSeed.seedRows, meaning_charge, meaning_bind, List.map_cons,
      List.append_assoc, List.singleton_append, PaperRecordingWordSeed.seeded, PaperMachineWord.withPart,
      PaperRecordingSeed.seedRows, first, inserted] using hlast

theorem seed_empty_support (bits : Nat) (input : PaperBankProgram.Records) :
    Owns bits (PaperInitialSearchSeed.records input .certificate) (IndexedSeed.empty : IndexedRefinement.State Nat) [] :=
  empty_owns bits

end DynamicLexBFS.PaperWholeSpaceOuterCallers
