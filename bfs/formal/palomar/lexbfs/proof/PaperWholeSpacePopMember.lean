module
public import PaperWholeSpaceSplitMember
public import PaperWholeSpaceInstalledPop

@[expose] public section

/-! S04.space / LEX:complexity:certificate_space. The actual installed pop
preserves canonical member fields through vertex erasure, optional cell
retirement, certificate replacement and the cell-map update. -/
namespace DynamicLexBFS.PaperWholeSpacePopMember
open History PaperHashBuckets PaperWordKeys PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperWholeSpaceRequestStates PaperWholeSpaceMemberInventory PaperIndexedWordFrame
open PaperWholeSpaceFieldSupport
open PaperWholeSpaceOuterCallers (popTail finishPop retire_keeps)

theorem partition_canonical {width : Nat} (bits : Nat) (vertices : List Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor) (hm : PaperOuterWordModel.Rep bits records state)
    (hc : PaperOuterWordModel.Closed bits state) (cells : PaperCellWordRange.Cells bits state.outer)
    (hw : 2*bits+3≤width) (row : 1<2^bits)
    (registered : ∀ cell v, (PaperRecordingFront.peek state).value=some (cell,v) → v∈vertices)
    (canonical : Canonical bits vertices records) :
    Canonical bits vertices (meaning (PaperWholeSpaceOuterCallers.pop width bits) c records).records := by
  rw [PaperWholeSpaceOuterCallers.pop,meaning_charge,meaning_bind,
    PaperFrontWordRead.peek_meaning bits records state c hm hw row cells]
  dsimp only
  cases front : (PaperRecordingFront.peek state).value with
  | none => exact canonical
  | some found =>
    obtain ⟨cell,v⟩ := found
    have codes := PaperFrontWordRead.peek_codes bits state hc cells cell v front
    let cursor := PaperFrontWordRead.peekCursor state c records
    let program := PaperMemberWordProgram.program width bits .erase v 0
    let a := meaning program cursor records
    let erased := (PaperRecordingCells.erase state.members v).value
    have edited := PaperMemberWordCorrect.program_correct bits .erase v 0 records state.members cursor
      hm.members hc.members hw row codes.2 (PaperCellWordRange.zero_cell bits)
    have canon := returned _ program cursor records
      (member_canonical bits vertices records state.members .erase v 0 cursor hm.members hc.members hw row
        codes.2 (PaperCellWordRange.zero_cell bits) (registered cell v front) canonical)
    have after : PaperMemberWordModel.Rep bits a.records erased := edited.represented
    rw [popTail,meaning_bind]
    change Canonical bits vertices
      (meaning (bind (PaperMemberWordEmpty.program width bits cell) (finishPop width bits cell v))
        a.cursor a.records).records
    rw [meaning_bind,PaperMemberWordEmpty.meaning_correct bits cell a.records erased a.cursor after hw row codes.1]
    dsimp only
    cases stop : (PaperRecordingCells.emptyCell erased cell).value with
    | false =>
      simpa only [finishPop,stop,Bool.false_eq_true,ite_false,meaning] using canon
    | true =>
      have outer := PaperOuterWordModel.outer_of_keeps bits records a.records state.outer hm.outer edited.outer
      have preserved := retire_keeps bits cell a.records state.outer
        (PaperLinearPolicy.choose a.cursor a.records.length)
        (fun q => ∃ back address, address<2^bits ∧ q=pack bits (PaperIndexedWordModel.tag back) 1 address)
        outer hc.outer hw (PaperMemberWordModel.cell_bound bits cell codes.1) (by
          rintro dir address bounded ⟨back,v',hv,eq⟩
          have same := (pack_injective bits _ 0 address _ 1 v' (Nat.two_pow_pos bits) bounded row hv eq).2.1
          omega)
      have final := frame_canonical bits vertices a.records _ preserved canon
      simpa only [finishPop,stop,ite_true,meaning_bind,meaning] using final

theorem installed_canonical {width : Nat} (bits : Nat) (vertices : List Nat) (source v time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (order : List Nat) (c : Cursor)
    (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (live : IndexedLinks.Rep state.partition.outer 0 order)
    (owned : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records)
    (hw : 2*bits+3≤width) (size : 7<2^bits) (hs : PaperMemberWordModel.Cell bits source)
    (hv : v<2^bits) (ht : time<2^bits) (hn : state.certificate.next+2<2^bits)
    (registered : ∀ cell w, (PaperRecordingFront.peek state.partition).value=some (cell,w) → w∈vertices)
    (canonical : Canonical bits vertices records) :
    Canonical bits vertices (meaning
      (PaperWholeSpaceInstalled.pop width bits state.certificate.next state.nextSlot source v time) c records).records := by
  let start := PaperLinearPolicy.choose c records.length
  let part := meaning (PaperWholeSpaceOuterCallers.pop width bits) start records
  let removed := (PaperRecordingFront.pop state.partition).value.2
  let target := (state.cellNode source).getD 0
  let empty := (PaperRecordingCells.emptyCell removed.members source).value
  let afterRead := PaperLinearPolicy.choose part.cursor part.records.length
  let node := meaning (PaperCertificateWord.certificatePop width bits state.certificate.next target
    source v time empty) afterRead part.records
  let map := meaning (PaperCellMapWord.pop width bits source state.certificate.next empty) node.cursor node.records
  have hsb := PaperMemberWordModel.cell_bound bits source hs
  have afterPart := partition_canonical bits vertices records state.partition start hm.partition hc.partition
    hc.cells hw (by omega) registered canonical
  have partFrame := PaperWholeSpaceOuterCallers.pop_certificate_frame bits records state.partition start
    hm.partition hc.partition hc.cells hw (by omega)
  have cert : PaperCertificateWord.Rep bits part.records state.certificate.heap := by
    intro k f hk hf
    rw [partFrame _ ⟨k,f,hk,by omega,rfl⟩]
    exact hm.certificate k f hk hf
  have normal := PaperWholeSpaceOuterCallers.pop_correct (width:=width) bits records state.partition order start
    ⟨hm.partition,hc.partition,hc.cells,live,owned⟩ hw (by omega)
  have afterNode := PaperCertificateWord.pop_correct bits target source v time empty part.records state.certificate
    afterRead cert hc.certificate hw (by omega) (PaperMachineWord.target_bound bits source state hc hsb)
    hn hsb hv ht
  have first := node_off_fields bits part.records node.records afterNode.frame
  have last := pop_map_off_fields (width:=width) bits source state.certificate.next empty node.records node.cursor
    hw size hsb (by omega)
  have frames := keeps_trans (OffFields bits) part.records node.records map.records first last
  have result := frame_canonical bits vertices part.records map.records (by
    rintro q ⟨back,address,bound,rfl⟩
    exact frames _ (PaperWholeSpaceSplitMember.member_off_fields bits size back address bound)) afterPart
  have members : PaperMemberWordModel.Rep bits part.records removed.members := by
    rw [← PaperWholeSpaceOuterCallers.released_members removed
      (PaperWholeSpaceOuterCallers.dropped state.partition)]
    exact normal.2.1.represented.members
  have tested := PaperMemberWordEmpty.meaning_correct bits source part.records removed.members part.cursor
    members hw (by omega) hs
  simp only [PaperWholeSpaceInstalled.pop,meaning_charge,meaning_bind,
    PaperCellMapWord.read_meaning bits source records state.cellNode c hm.map hw size hsb,meaning]
  let test := meaning (PaperMemberWordEmpty.program width bits source) part.cursor part.records
  let updated := meaning (PaperCertificateWord.certificatePop width bits state.certificate.next target
    source v time test.answer) test.cursor test.records
  change Canonical bits vertices
    (meaning (PaperCellMapWord.pop width bits source state.certificate.next test.answer)
      updated.cursor updated.records).records
  dsimp only [updated,test]
  rw [tested]
  exact result

end DynamicLexBFS.PaperWholeSpacePopMember
