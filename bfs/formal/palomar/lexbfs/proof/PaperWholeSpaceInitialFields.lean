module
public import PaperWholeSpaceFieldSupport
public import PaperWholeSpaceOuterSeed

@[expose] public section

/-! The actual initial certificate bank starts empty. Its header writes
only the defined fields, and seeding leaves this key family untouched. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialFields
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperIndexedWordFrame PaperWholeSpaceFieldSupport PaperWholeSpaceOuterCallers

theorem header_off_fields {width : Nat} (bits : Nat) (cut : Bool) (c : Cursor)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) :
    Keeps (OffFields bits) [] (meaning (PaperRecordingWordHeader.program width bits cut) c []).records := by
  let a := meaning (PaperCertificateWord.writeFrom width bits 1 (some ⟨0,0,.cell 1⟩) 7) c []
  have hf := PaperCertificateWord.write_frame (width:=width) bits 1 (some ⟨0,0,.cell 1⟩) [] c
    (by omega) (by omega) (by omega) (by
      intro node he
      cases he
      change 0<2^bits ∧ 0<2^bits ∧ 0<2^bits ∧ 1<2^bits ∧ 0<2^bits ∧ 0<2^bits ∧ 0<2^bits
      omega)
  have ha := node_off_fields bits [] a.records hf
  let b := meaning (PaperCellMapWord.write width bits 1 (some 1)) a.cursor a.records
  have hb := write_map_off_fields (width:=width) bits 1 (some 1) a.records a.cursor (by omega) hsize (by omega)
    (by intro n he; cases he; omega)
  have first := keeps_trans _ [] a.records b.records ha hb
  cases cut with
  | false =>
    simp only [PaperRecordingWordHeader.program, Bool.false_eq_true, ite_false, meaning_bind, meaning]
    exact first
  | true =>
    let old := PaperRecordingWordHeader.rooted
    have hroot := (PaperRecordingWordHeader.program_correct (width:=width) bits false c hw hsize).1
    have hr : PaperMachineWord.Rep bits b.records old := hroot.represented
    have closed : PaperMachineWord.Closed bits old := hroot.closed
    let d := meaning (PaperCertificateWord.fork width bits 2 1 .root 0 (.cell 2) (.cell 1)) b.cursor b.records
    have hmodel := PaperCertificateWord.fork_correct (width:=width) bits 1 .root 0 (.cell 2) (.cell 1)
      b.records old.certificate b.cursor hr.certificate closed.certificate (by omega) (by omega) (by omega)
      (by change 2+2<2^bits; omega) (by omega) True.intro
      (by change 2<2^bits; omega) (by change 1<2^bits; omega)
    have hd := node_off_fields bits b.records d.records hmodel.frame
    let e := meaning (PaperCellMapWord.hit width bits 1 2 2) d.cursor d.records
    have he := hit_map_off_fields (width:=width) bits 1 2 2 d.records d.cursor (by omega) hsize (by omega) (by omega) (by omega)
    simp only [PaperRecordingWordHeader.program, ite_true, meaning_bind, meaning]
    exact keeps_trans _ [] b.records e.records first (keeps_trans _ b.records d.records e.records hd he)

theorem header_owns {width : Nat} (bits : Nat) (cut : Bool) (c : Cursor)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) :
    let out := meaning (PaperRecordingWordHeader.program width bits cut) c []
    Owns bits out.records (PaperRecordingWordHeader.state cut).partition [] ∧ NoUnused bits out.records := by
  let out := meaning (PaperRecordingWordHeader.program width bits cut) c []
  have model := (PaperRecordingWordHeader.program_correct (width:=width) bits cut c hw hsize).1
  have frame := header_off_fields (width:=width) bits cut c hw hsize
  have emptyPart : (PaperRecordingWordHeader.state cut).partition = (IndexedSeed.empty : IndexedRefinement.State Nat) := by
    cases cut <;> rfl
  have live : IndexedLinks.Rep (PaperRecordingWordHeader.state cut).partition.outer 0 [] := by
    rw [emptyPart]
    exact (empty_owns bits).live
  exact ⟨⟨model.represented.partition,model.closed.partition,model.closed.cells,live,
      support_frame bits [0] [] out.records (empty_owns bits).supported
        (outer_of_off_fields bits [] out.records hsize frame)⟩,
    keep_off_fields bits [] out.records (empty bits) frame⟩

theorem seed_tagged_frame {width : Nat} (bits : Nat) (rows : List (Nat × List Nat))
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (hsize : 1<2^bits)
    (hr : ∀ row ∈ rows, PaperMemberWordModel.Cell bits row.1 ∧
      ∀ v ∈ row.2, PaperMemberWordModel.Vertex bits v) :
    PaperMachineFrame.Frame bits records (meaning (PaperRecordingWordSeed.seedRows width bits rows) c records).records := by
  induction rows generalizing records state c with
  | nil => exact keeps_refl _ records
  | cons row rows ih =>
    obtain ⟨cell, vertices⟩ := row
    have hcodes := hr (cell,vertices) List.mem_cons_self
    let first := meaning (PaperOuterWordProgram.appendCell width bits cell vertices) c records
    let next := (PaperRecordingCells.appendCell state cell vertices).value
    have correctness := PaperOuterWordProgram.append_correct bits cell vertices records state c hm hc hw hsize hcodes.2 hcodes.1
    have hf := PaperRecordingWordFrame.append_frame bits cell vertices records state c hm hc hw hsize hcodes.2 hcodes.1
    have ht := ih first.records next first.cursor correctness.represented correctness.closed
      (fun q hq => hr q (List.mem_cons_of_mem _ hq))
    simp only [PaperRecordingWordSeed.seedRows, meaning_charge, meaning_bind]
    exact keeps_trans _ records first.records _ hf ht

theorem create_support {width : Nat} (bits r : Nat) (V : List Nat) (c : Cursor)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hr : PaperMemberWordModel.Vertex bits r)
    (hv : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v) :
    let out := meaning (PaperRecordingWordSeed.create width bits r V) c []
    let rows := PaperRecordingWordHeader.rows r (PaperRecordingSeed.erase r V).value
    Owns bits out.records (PaperRecordingSeed.create r V).value.1.partition (rows.map Prod.fst) ∧ NoUnused bits out.records := by
  let residue := (PaperRecordingSeed.erase r V).value
  let cut := PaperRecordingWordHeader.splitRoot residue
  let rows := PaperRecordingWordHeader.rows r residue
  let header := PaperRecordingWordHeader.state cut
  let first := meaning (PaperRecordingWordHeader.program width bits cut) c []
  let last := meaning (PaperRecordingWordSeed.seedRows width bits rows) first.cursor first.records
  have hfirst := header_owns (width:=width) bits cut c hw hsize
  have hrows := PaperRecordingWordSeed.rows_bounded bits r residue hsize hr
    (fun v hm => hv v (PaperRecordingWordSeed.erase_mem r V v hm))
  have unique : (0 :: ([] ++ rows.map Prod.fst)).Nodup := by
    by_cases hempty : residue = []
    · simp only [rows, PaperRecordingWordHeader.rows, ite_eq_left hempty, List.nil_append, List.map_cons,
        List.map_nil]
      decide
    · simp only [rows, PaperRecordingWordHeader.rows, ite_eq_right hempty, List.nil_append, List.map_cons,
        List.map_nil]
      decide
  have hlast := seed_owns (width:=width) bits rows [] first.records header first.cursor hfirst.1 (by omega) (by omega) hrows unique
  have frame := seed_tagged_frame (width:=width) bits rows first.records header.partition first.cursor
    hfirst.1.represented hfirst.1.closed (by omega) (by omega) hrows
  simp only [PaperRecordingWordSeed.create, meaning_charge, meaning_bind, meaning]
  rw [PaperRecordingWordSeed.create_state]
  exact ⟨hlast, keep_tagged bits first.records last.records hfirst.2 frame⟩

theorem seed_certificate_support {width : Nat} (bits r : Nat) (V : List Nat) (input : PaperBankProgram.Records)
    (control : PaperBankProgram.Cursors)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hr : PaperMemberWordModel.Vertex bits r)
    (hv : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v) :
    let out := PaperBankProgram.meaning (PaperInitialSearchSeed.program width bits r V)
      (PaperInitialSearchSeed.records input) (PaperInitialSearchSeed.cursors control)
    let rows := PaperRecordingWordHeader.rows r (PaperRecordingSeed.erase r V).value
    Owns bits (out.records .certificate) (InitialState.start r V).base.partition (rows.map Prod.fst) ∧
      NoUnused bits (out.records .certificate) := by
  have supplied := create_support (width:=width) bits r V ⟨0,0⟩ hw hsize hr hv
  have base := congrArg Prod.fst (PaperRecordingSeed.create_refines r V).1
  change (PaperRecordingSeed.create r V).value.1 = (InitialState.start r V).base at base
  rw [base] at supplied
  simp only [PaperInitialSearchSeed.program, PaperBankProgram.meaning_lift, PaperBankProgram.put,
    ite_true, PaperInitialSearchSeed.records, PaperInitialSearchSeed.cursors]
  exact supplied

end DynamicLexBFS.PaperWholeSpaceInitialFields
