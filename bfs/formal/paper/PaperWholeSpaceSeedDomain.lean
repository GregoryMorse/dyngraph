module
public import PaperWholeSpacePartitionDomain
public import PaperWholeSpaceInitialFields

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. The certificate starts with
no dictionary entries. The actual header and input seed writes establish
all-key coverage for the first reachable-cell search state. -/
namespace DynamicLexBFS.PaperWholeSpaceEntry
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperIndexedWordFrame

theorem seed_rows_domain {width : Nat} (bits : Nat) (rows : List (Nat × List Nat)) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor) (hm : PaperOuterWordModel.Rep bits records state)
    (hc : PaperOuterWordModel.Closed bits state) (hw : 2*bits+3≤width) (row : 1<2^bits)
    (labels : ∀ x∈rows, PaperMemberWordModel.Cell bits x.1 ∧
       ∀ v∈x.2, PaperMemberWordModel.Vertex bits v) :
    CertificateFrame bits records (meaning (PaperRecordingWordSeed.seedRows width bits rows) c records).records := by
  induction rows generalizing records state c with
  | nil => exact keeps_refl _ _
  | cons next rest ih =>
    obtain ⟨target,vs⟩ := next
    let first := meaning (PaperOuterWordProgram.appendCell width bits target vs) c records
    have fit := labels (target,vs) List.mem_cons_self
    have front := append_cell_domain (width:=width) bits target vs records state c hm hc hw row fit.2 fit.1
    have checked := PaperOuterWordProgram.append_correct (width:=width) bits target vs records state c hm hc hw row fit.2 fit.1
    have later := ih first.records (PaperRecordingCells.appendCell state target vs).value first.cursor
      checked.represented checked.closed (fun x mem => labels x (List.mem_cons_of_mem _ mem))
    simp only [PaperRecordingWordSeed.seedRows,meaning_charge,meaning_bind]
    exact keeps_trans _ records first.records _ front later

theorem create_seed_domain {width : Nat} (bits r : Nat) (V : List Nat) (c : Cursor)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (root : PaperMemberWordModel.Vertex bits r)
    (labels : ∀ v∈V, PaperMemberWordModel.Vertex bits v) :
    OnlyCertificate bits (meaning (PaperRecordingWordSeed.create width bits r V) c []).records := by
  let residue := (PaperRecordingSeed.erase r V).value
  let cut := PaperRecordingWordHeader.splitRoot residue
  let rows := PaperRecordingWordHeader.rows r residue
  let a := meaning (PaperRecordingWordHeader.program width bits cut) c []
  let state := (PaperRecordingWordHeader.state cut).partition
  have allowed := PaperWholeSpaceInitialFields.header_off_fields (width:=width) bits cut c hw size
  have front : CertificateFrame bits [] a.records := by
    intro q unknown
    apply allowed q
    rintro ⟨node,field,hn,hf,eq⟩
    exact unknown (tagged_certificate bits q ⟨node,field,hn,by omega,eq⟩)
  have checked := (PaperRecordingWordHeader.program_correct (width:=width) bits cut c hw size).1
  have fits := PaperRecordingWordSeed.rows_bounded bits r residue size root
    (fun v mem => labels v (PaperRecordingWordSeed.erase_mem r V v mem))
  have last := seed_rows_domain (width:=width) bits rows a.records state a.cursor
    checked.represented.partition checked.closed.partition (by omega) (by omega) fits
  have full := keeps_trans (fun q => ¬ CertificateKey bits q) [] a.records _ front last
  have empty : OnlyCertificate bits [] := by simp [OnlyCertificate]
  simpa only [PaperRecordingWordSeed.create,meaning_charge,meaning_bind,meaning] using
    keeps_certificate_domain bits [] _ empty full

theorem initial_bank_domain {width : Nat} (bits r : Nat) (V : List Nat)
    (records : PaperBankProgram.Records) (cursors : PaperBankProgram.Cursors)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (root : PaperMemberWordModel.Vertex bits r)
    (labels : ∀ v∈V, PaperMemberWordModel.Vertex bits v) :
    OnlyCertificate bits ((PaperBankProgram.meaning (PaperInitialSearchSeed.program width bits r V)
      (PaperInitialSearchSeed.records records) (PaperInitialSearchSeed.cursors cursors)).records .certificate) := by
  simpa only [PaperInitialSearchSeed.program,PaperBankProgram.meaning_lift,PaperBankProgram.put,
    ite_true,PaperInitialSearchSeed.records,PaperInitialSearchSeed.cursors] using
    create_seed_domain (width:=width) bits r V ⟨0,0⟩ hw size root labels

end DynamicLexBFS.PaperWholeSpaceEntry
