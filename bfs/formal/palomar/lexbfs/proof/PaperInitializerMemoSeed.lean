module
public import PaperInitializerMemoMachine

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Derive the fresh certificate's empty memo scratch through the actual
header and row seeding. No post-initialization scratch condition is assumed. -/
namespace DynamicLexBFS.PaperInitializerMemoSeed
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperMachineWord PaperIndexedWordFrame PaperInitializerMemoCells PaperRecordingWordHeader

theorem header {width : Nat} (bits : Nat) (cut : Bool) (c : Cursor)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) :
    Frame bits [] (meaning (PaperRecordingWordHeader.program width bits cut) c []).records := by
  have he := vacant_model bits hsize
  let a := meaning (PaperCertificateWord.writeFrom width bits 1 (some ⟨0,0,.cell 1⟩) 7) c []
  let nodeState := withCertificate vacant ⟨CertificateHeap.write vacant.certificate.heap 1 (some ⟨0,0,.cell 1⟩),2⟩
  have bounds : ∀ node,(some (⟨0,0,.cell 1⟩ : Node Nat))=some node →
      PaperCertificateWord.Bound bits (PaperCertificateWord.row node) := by
    intro node hn;cases hn
    change 0<2^bits ∧ 0<2^bits ∧ 0<2^bits ∧ 1<2^bits ∧ 0<2^bits ∧ 0<2^bits ∧ 0<2^bits
    omega
  have ha := node_model (width:=width) bits 1 (some ⟨0,0,.cell 1⟩) [] vacant c he.1 he.2 (by omega) hsize (by omega) bounds
  have first := PaperRegistrationPart.node_memo bits [] a.records
    (PaperCertificateWord.write_frame (width:=width) bits 1 (some ⟨0,0,.cell 1⟩) [] c (by omega) (by omega) (by omega) bounds)
  let b := meaning (PaperCellMapWord.write width bits 1 (some 1)) a.cursor a.records
  have hb := map_model (width:=width) bits 1 (some 1) a.records nodeState a.cursor ha.1 ha.2.1 (by omega) hsize (by omega)
    (by intro n hn;cases hn;omega)
  have middle := PaperRegistrationPart.map_memo (width:=width) bits 1 (some 1) a.records a.cursor (by omega) hsize
    (by omega) (by intro n hn;cases hn;omega)
  have hr : Rep bits b.records rooted ∧ Closed bits rooted := ⟨hb.1,hb.2.1⟩
  cases cut with
  | false =>
    simp only [PaperRecordingWordHeader.program,Bool.false_eq_true,ite_false,meaning_bind,meaning]
    exact keeps_trans _ [] a.records _ first middle
  | true =>
    let d := meaning (PaperCertificateWord.fork width bits 2 1 .root 0 (.cell 2) (.cell 1)) b.cursor b.records
    have hd := PaperCertificateWord.fork_correct (width:=width) bits 1 .root 0 (.cell 2) (.cell 1) b.records rooted.certificate b.cursor
      hr.1.certificate hr.2.certificate (by omega) (by omega) (by omega) (by change 2+2<2^bits;omega) (by omega) True.intro
      (by change 2<2^bits;omega) (by change 1<2^bits;omega)
    have forkFrame := PaperRegistrationPart.node_memo bits b.records d.records hd.frame
    have last := PaperInitializerMemoMachine.hit (width:=width) bits 1 2 2 d.records d.cursor (by omega) hsize
      (by omega) (by omega) (by omega)
    simp only [PaperRecordingWordHeader.program,ite_true,meaning_bind,meaning]
    exact keeps_trans _ [] a.records _ first
      (keeps_trans _ a.records b.records _ middle (keeps_trans _ b.records d.records _ forkFrame last))

theorem rows {width : Nat} (bits : Nat) (todo : List (Nat × List Nat)) (records : List Entry)
    (old : CertificateMachine.State Nat) (c : Cursor) (hm : Rep bits records old) (hc : Closed bits old)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (hr : ∀ row,row∈todo → PaperMemberWordModel.Cell bits row.1 ∧ ∀ v,v∈row.2 → PaperMemberWordModel.Vertex bits v) :
    Frame bits records (meaning (PaperRecordingWordSeed.seedRows width bits todo) c records).records := by
  induction todo generalizing records old c with
  | nil => exact keeps_refl _ _
  | cons row rest ih =>
    rcases row with ⟨cell,vs⟩
    have hrow := hr (cell,vs) List.mem_cons_self
    let firstSource := PaperRecordingCells.appendCell old.partition cell vs
    let first := meaning (PaperOuterWordProgram.appendCell width bits cell vs) c records
    have hp := PaperOuterWordProgram.append_correct (width:=width) bits cell vs records old.partition c hm.partition hc.partition (by omega) (by omega) hrow.2 hrow.1
    have hf := PaperRecordingWordFrame.append_frame (width:=width) bits cell vs records old.partition c hm.partition hc.partition (by omega) (by omega) hrow.2 hrow.1
    have hpm := part_model bits records old first firstSource.value hm hc hsize hp.represented hp.closed
      (PaperCellWordRange.append_cells bits cell vs old.partition hc.cells hrow.1) hf
    have frame := PaperInitializerMemoCells.append_frame (width:=width) bits cell vs records old.partition c
      hm.partition hc.partition (by omega) (by omega) hrow.2 hrow.1
    have tail := ih first.records (withPart old firstSource.value) first.cursor hpm.1 hpm.2
      (fun q hq => hr q (List.mem_cons_of_mem _ hq))
    simp only [PaperRecordingWordSeed.seedRows,meaning_charge,meaning_bind]
    exact keeps_trans _ records first.records _ frame tail

theorem create {width : Nat} (bits r : Nat) (V : List Nat) (c : Cursor)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hr : PaperMemberWordModel.Vertex bits r)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v) :
    PaperPositionWordModel.Rep bits (meaning (PaperRecordingWordSeed.create width bits r V) c []).records (fun _ => none) := by
  let residue := PaperRecordingSeed.erase r V
  let todo := PaperRecordingWordHeader.rows r residue.value
  let initial := PaperRecordingWordHeader.state (PaperRecordingWordHeader.splitRoot residue.value)
  let first := meaning (PaperRecordingWordHeader.program width bits (PaperRecordingWordHeader.splitRoot residue.value)) c []
  have checked := PaperRecordingWordHeader.program_correct (width:=width) bits
    (PaperRecordingWordHeader.splitRoot residue.value) c hw hsize
  have hrows := PaperRecordingWordSeed.rows_bounded bits r residue.value hsize hr
    (fun v h => hv v (PaperRecordingWordSeed.erase_mem r V v h))
  have firstFrame := header (width:=width) bits (PaperRecordingWordHeader.splitRoot residue.value) c hw hsize
  have lastFrame := rows (width:=width) bits todo first.records initial first.cursor checked.1.represented checked.1.closed hw hsize hrows
  have frame : Frame bits [] (meaning (PaperRecordingWordSeed.create width bits r V) c []).records := by
    simp only [PaperRecordingWordSeed.create,meaning_charge,meaning_bind,meaning]
    exact keeps_trans _ [] first.records _ firstFrame lastFrame
  exact PaperRegistrationPart.memo_transport bits [] _ (fun _ => none) (fun _ _ => rfl) frame

end DynamicLexBFS.PaperInitializerMemoSeed
