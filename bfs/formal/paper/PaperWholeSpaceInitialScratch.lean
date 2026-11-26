module
public import PaperWholeSpaceInitialSearch
public import PaperWholeSpaceScratchPhases

@[expose] public section

/-! D4.2 / LEX:extra:setup and S04.space. The actual root seed writes only
certificate, partition and member fields. Both scratch regions start empty. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialSearch
open PaperBankProgram PaperLinearCursor
open PaperWholeSpaceScratch

theorem initialized_seed_scratch {width : Nat} (bits r : Nat) (V : List Nat)
    (input : Records) (control : Cursors)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (root : PaperMemberWordModel.Vertex bits r)
    (labels : ∀ v∈V,PaperMemberWordModel.Vertex bits v) :
    Empty bits ((PaperBankProgram.meaning (PaperInitialSearchSeed.program width bits r V)
      (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control)).records .certificate) := by
  let c := (PaperInitialSearchSeed.cursors control) .certificate
  let residue := (PaperRecordingSeed.erase r V).value
  let cut := PaperRecordingWordHeader.splitRoot residue
  let rows := PaperRecordingWordHeader.rows r residue
  let header := PaperRecordingWordHeader.state cut
  let first := PaperRequestProgram.meaning (PaperRecordingWordHeader.program width bits cut) c []
  let last := PaperRequestProgram.meaning (PaperRecordingWordSeed.seedRows width bits rows) first.cursor first.records
  have frame := PaperWholeSpaceInitialFields.header_off_fields (width:=width) bits cut c hw size
  have blank : Empty bits first.records :=
    transport bits [] first.records (empty bits) (fun q qkey => frame q (off_fields bits q size qkey))
  have hm := (PaperRecordingWordHeader.program_correct (width:=width) bits cut c hw size).1
  have fits := PaperRecordingWordSeed.rows_bounded bits r residue size root
    (fun v member => labels v (PaperRecordingWordSeed.erase_mem r V v member))
  have next := seed_frame (width:=width) bits rows first.records header.partition first.cursor
    hm.represented.partition hm.closed.partition (by omega) (by omega) fits
  have observed : Empty bits last.records := transport bits first.records last.records blank next
  simp only [PaperInitialSearchSeed.program,PaperBankProgram.meaning_lift,PaperBankProgram.put,ite_true]
  change Empty bits (PaperRequestProgram.meaning (PaperRecordingWordSeed.create width bits r V) c []).records
  simpa only [PaperRecordingWordSeed.create,PaperRequestBind.meaning_charge,PaperRequestBind.meaning_bind,
    PaperRequestProgram.meaning] using observed

end DynamicLexBFS.PaperWholeSpaceInitialSearch
