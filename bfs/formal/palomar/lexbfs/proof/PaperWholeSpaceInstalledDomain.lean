module
public import PaperWholeSpacePartitionDomain
public import PaperWholeSpaceInstalledScratch

@[expose] public section

set_option maxRecDepth 2048

/-! D4 / LEX:complexity:certificate_space. The release-aware partition
operations, certificate forks and cell-map writes keep the certificate's
keys inside the known families. The proof follows the actual replies. -/
namespace DynamicLexBFS.PaperWholeSpaceEntry
open History PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperIndexedWordFrame
open PaperWholeSpaceFieldSupport

theorem off_fields_domain (bits : Nat) (before after : List Entry) (size : 7<2^bits)
    (frame : Keeps (OffFields bits) before after) : CertificateFrame bits before after := by
  intro q unknown
  apply frame q
  rintro ⟨node,field,hn,hf,eq⟩
  exact unknown (tagged_certificate bits q ⟨node,field,hn,by omega,eq⟩)

theorem partition_pop_domain {width : Nat} (bits : Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (cells : PaperCellWordRange.Cells bits state.outer) (hw : 2*bits+3≤width) (row : 1<2^bits) :
    CertificateFrame bits records (meaning (PaperWholeSpaceOuterCallers.pop width bits) c records).records := by
  simp only [PaperWholeSpaceOuterCallers.pop,meaning_charge,meaning_bind,
    PaperFrontWordRead.peek_meaning bits records state c hm hw row cells]
  cases peek : (PaperRecordingFront.peek state).value with
  | none => exact keeps_refl _ _
  | some pair =>
    obtain ⟨cell,v⟩ := pair
    have codes := PaperFrontWordRead.peek_codes bits state hc cells cell v peek
    let start := PaperFrontWordRead.peekCursor state c records
    let first := meaning (PaperMemberWordProgram.program width bits .erase v 0) start records
    let erased := (PaperRecordingCells.erase state.members v).value
    let after := PaperLinearPolicy.choose first.cursor first.records.length
    have zero := PaperCellWordRange.zero_cell bits
    have cut := member_program_domain (width:=width) bits .erase v 0 records state.members start
      hm.members hc.members hw row codes.2 zero
    have changed := PaperMemberWordCorrect.program_correct (width:=width) bits .erase v 0 records state.members start
      hm.members hc.members hw row codes.2 zero
    have inner : PaperMemberWordModel.Rep bits first.records erased := changed.represented
    have outer := PaperOuterWordModel.outer_of_keeps bits records first.records state.outer hm.outer changed.outer
    have retire := PaperWholeSpaceOuterCallers.retire_keeps (width:=width) bits cell first.records state.outer after
      (fun q => ¬ CertificateKey bits q) outer hc.outer hw (PaperMemberWordModel.cell_bound bits cell codes.1)
      (fun back address bound unknown => unknown (outer_key bits back address bound))
    simp only [PaperWholeSpaceOuterCallers.popTail,meaning_bind]
    rw [PaperMemberWordEmpty.meaning_correct bits cell first.records erased first.cursor inner hw row codes.1]
    dsimp only
    cases flag : (PaperRecordingCells.emptyCell erased cell).value with
    | false =>
      simpa only [PaperWholeSpaceOuterCallers.finishPop,flag,Bool.false_eq_true,ite_false,meaning] using cut
    | true =>
      simp only [PaperWholeSpaceOuterCallers.finishPop,ite_true,meaning_bind,meaning]
      change CertificateFrame bits records
        (meaning (PaperWholeSpaceListRelease.retire width bits 0 (some 0) cell) after first.records).records
      exact keeps_trans (fun q => ¬ CertificateKey bits q) records first.records _ cut retire

theorem partition_split_domain {width : Nat} (bits source slot : Nat) (hits : List Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (row : 1<2^bits) (labels : ∀ v∈hits,PaperMemberWordModel.Vertex bits v)
    (hs : PaperMemberWordModel.Cell bits source) (hf : PaperMemberWordModel.Cell bits slot) :
    CertificateFrame bits records
      (meaning (PaperWholeSpaceOuterCallers.split width bits source slot hits) c records).records := by
  let a := meaning (PaperMemberWordLoops.batch width bits false slot hits) c records
  let moved := (PaperRecordingCells.transfer slot hits state.members).value
  let after := PaperLinearPolicy.choose a.cursor a.records.length
  let drop := (PaperRecordingCells.emptyCell moved source).value
  have first := member_batch_domain (width:=width) bits false slot hits records state.members c
    hm.members hc.members hw row labels hf
  have checked := PaperOuterWordProgram.batch_correct (width:=width) bits false slot hits records state c
    hm hc hw row labels hf
  rw [PaperMemberWordLoops.transfer_source] at checked
  have test := PaperMemberWordEmpty.meaning_correct (width:=width) bits source a.records moved a.cursor
    checked.represented.members hw row hs
  have last := PaperWholeSpaceOuterCallers.splice_keeps (width:=width) bits source slot drop a.records state.outer after
    (fun q => ¬ CertificateKey bits q) checked.represented.outer hc.outer hw
    (PaperMemberWordModel.cell_bound bits source hs) (PaperMemberWordModel.cell_bound bits slot hf)
    (fun back address bound unknown => unknown (outer_key bits back address bound))
  simp only [PaperWholeSpaceOuterCallers.split,meaning_charge,meaning_bind]
  rw [test]
  exact keeps_trans (fun q => ¬ CertificateKey bits q) records a.records _ first last

theorem installed_split_domain {width : Nat} (bits source : Nat) (hits : List Nat) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hw : 2*bits+3≤width) (size : 7<2^bits) (hs : PaperMemberWordModel.Cell bits source)
    (labels : ∀ v∈hits,PaperMemberWordModel.Vertex bits v) (p : pivot<2^bits) (t : time<2^bits)
    (nodes : state.certificate.next+2<2^bits) :
    CertificateFrame bits records (meaning (PaperWholeSpaceInstalled.split width bits state.certificate.next state.nextSlot
      source hits pivot time) c records).records := by
  let start := PaperLinearPolicy.choose c records.length
  let a := meaning (PaperWholeSpaceOuterCallers.split width bits source state.nextSlot hits) start records
  have src := PaperMemberWordModel.cell_bound bits source hs
  have fresh := PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot
  have first := partition_split_domain (width:=width) bits source state.nextSlot hits records state.partition
    start hm.partition hc.partition hw (by omega) labels hs hc.slot
  have tags := PaperWholeSpaceOuterCallers.split_certificate_frame (width:=width) bits source state.nextSlot hits
    records state.partition start hm.partition hc.partition hw (by omega) labels hs hc.slot
  have rep := PaperMachineFrame.node_rep bits records a.records state.certificate.heap hm.certificate (by omega) tags
  let b := meaning (PaperCertificateWord.fork width bits state.certificate.next ((state.cellNode source).getD 0)
    (.hit pivot) time (.cell state.nextSlot) (.cell source)) a.cursor a.records
  have fork := PaperCertificateWord.fork_correct bits ((state.cellNode source).getD 0) (.hit pivot) time
    (.cell state.nextSlot) (.cell source) a.records state.certificate a.cursor rep hc.certificate
    hw (by omega) (PaperMachineWord.target_bound bits source state hc src) nodes t p fresh src
  have map := hit_map_off_fields (width:=width) bits source state.nextSlot state.certificate.next b.records b.cursor
    hw size src fresh (by omega)
  simp only [PaperWholeSpaceInstalled.split,meaning_charge,meaning_bind,
    PaperCellMapWord.read_meaning bits source records state.cellNode c hm.map hw size src,meaning]
  exact keeps_trans _ records a.records _ first
    (keeps_trans _ a.records b.records _ (node_domain bits a.records b.records size fork.frame)
      (off_fields_domain bits b.records _ size map))

theorem installed_pop_domain {width : Nat} (bits source v time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hw : 2*bits+3≤width) (size : 7<2^bits) (hs : PaperMemberWordModel.Cell bits source)
    (hv : v<2^bits) (t : time<2^bits) (nodes : state.certificate.next+2<2^bits) :
    CertificateFrame bits records (meaning (PaperWholeSpaceInstalled.pop width bits state.certificate.next state.nextSlot
      source v time) c records).records := by
  let start := PaperLinearPolicy.choose c records.length
  let a := meaning (PaperWholeSpaceOuterCallers.pop width bits) start records
  let e := meaning (PaperMemberWordEmpty.program width bits source) a.cursor a.records
  have bound := PaperMemberWordModel.cell_bound bits source hs
  have front := partition_pop_domain (width:=width) bits records state.partition start
    hm.partition hc.partition hc.cells hw (by omega)
  have tags := PaperWholeSpaceOuterCallers.pop_certificate_frame (width:=width) bits records state.partition
    start hm.partition hc.partition hc.cells hw (by omega)
  have rep := PaperMachineFrame.node_rep bits records a.records state.certificate.heap hm.certificate (by omega) tags
  let b := meaning (PaperCertificateWord.certificatePop width bits state.certificate.next ((state.cellNode source).getD 0)
    source v time e.answer) e.cursor a.records
  have popped := PaperCertificateWord.pop_correct bits ((state.cellNode source).getD 0) source v time e.answer
    a.records state.certificate e.cursor rep hc.certificate hw (by omega)
    (PaperMachineWord.target_bound bits source state hc bound) nodes bound hv t
  have map := pop_map_off_fields (width:=width) bits source state.certificate.next e.answer b.records b.cursor
    hw size bound (by omega)
  simp only [PaperWholeSpaceInstalled.pop,meaning_charge,meaning_bind,
    PaperCellMapWord.read_meaning bits source records state.cellNode c hm.map hw size bound,meaning]
  change CertificateFrame bits records
    (meaning (PaperCellMapWord.pop width bits source state.certificate.next e.answer) b.cursor b.records).records
  exact keeps_trans _ records a.records _ front
    (keeps_trans _ a.records b.records _ (node_domain bits a.records b.records size popped.frame)
      (off_fields_domain bits b.records _ size map))

end DynamicLexBFS.PaperWholeSpaceEntry
