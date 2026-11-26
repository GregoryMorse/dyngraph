module
public import PaperInitializerMemoCells

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Compose existing machine primitives with the memo-region frame.
This is initialization scratch preservation, not a new implementation. -/
namespace DynamicLexBFS.PaperInitializerMemoMachine
open History PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperMachineWord PaperIndexedWordFrame PaperInitializerMemoCells

theorem hit {width : Nat} (bits source fresh next : Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hs : source<2^bits)
    (hf : fresh<2^bits) (hn : next+1<2^bits) :
    Frame bits records (meaning (PaperCellMapWord.hit width bits source fresh next) c records).records := by
  exact bind_frame bits (PaperCellMapWord.write width bits source (some (next+1)))
    (fun _ => PaperCellMapWord.write width bits fresh (some next)) records c
    (PaperRegistrationPart.map_memo bits source (some (next+1)) records c hw hsize hs
      (by intro n h;cases h;exact hn))
    (PaperRegistrationPart.map_memo bits fresh (some next) _ _ hw hsize hf
      (by intro n h;cases h;omega))

theorem split {width : Nat} (bits source : Nat) (hits : List Nat) (pivot time : Nat) (records : List Entry)
    (state : CertificateMachine.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hs : PaperMemberWordModel.Cell bits source)
    (hv : ∀ v,v∈hits → PaperMemberWordModel.Vertex bits v) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2<2^bits) :
    Frame bits records
      (meaning (PaperMachineWord.split width bits state.certificate.next state.nextSlot source hits pivot time) c records).records := by
  let start := PaperLinearPolicy.choose c records.length
  let moved := PaperRecordingCells.split state.partition source state.nextSlot hits
  let a := meaning (PaperOuterWordProgram.split width bits source state.nextSlot hits) start records
  have ha := PaperOuterWordProgram.split_correct bits source state.nextSlot hits records state.partition start hm.partition hc.partition hw
    (by omega) hv hs hc.slot
  have haf := PaperMachineFrame.split_frame bits source state.nextSlot hits records state.partition start hm.partition hc.partition hw
    (by omega) hv hs hc.slot
  have ham := part_model bits records state a moved.value hm hc hsize ha.represented ha.closed
    (PaperCellWordRange.split_cells bits source state.nextSlot hits state.partition hc.cells hs hc.slot) haf
  have first := PaperInitializerMemoCells.split_frame bits source state.nextSlot hits records state.partition start
    hm.partition hc.partition hw (by omega) hv hs hc.slot
  let b := meaning (PaperCertificateWord.fork width bits state.certificate.next ((state.cellNode source).getD 0)
    (.hit pivot) time (.cell state.nextSlot) (.cell source)) a.cursor a.records
  have hb := PaperCertificateWord.fork_correct bits ((state.cellNode source).getD 0) (.hit pivot) time (.cell state.nextSlot) (.cell source)
    a.records state.certificate a.cursor ham.1.certificate ham.2.certificate hw (by omega)
    (target_bound bits source state hc (PaperMemberWordModel.cell_bound bits source hs)) hnext htime hpivot
    (PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot) (PaperMemberWordModel.cell_bound bits source hs)
  have middle := PaperRegistrationPart.node_memo bits a.records b.records hb.frame
  have last := hit bits source state.nextSlot state.certificate.next b.records b.cursor hw hsize
    (PaperMemberWordModel.cell_bound bits source hs) (PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot) (by omega)
  simp only [PaperMachineWord.split,meaning_charge,meaning_bind,
    PaperCellMapWord.read_meaning bits source records state.cellNode c hm.map hw hsize (PaperMemberWordModel.cell_bound bits source hs),meaning]
  exact keeps_trans _ records a.records _ first (keeps_trans _ a.records b.records _ middle last)

theorem pop {width : Nat} (bits source v time : Nat) (records : List Entry) (state : CertificateMachine.State Nat)
    (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits) (htime : time<2^bits) (hnext : state.certificate.next+2<2^bits) :
    Frame bits records
      (meaning (PaperMachineWord.pop width bits state.certificate.next state.nextSlot source v time) c records).records := by
  let start := PaperLinearPolicy.choose c records.length
  let removed := PaperRecordingFront.pop state.partition
  let a := meaning (PaperFrontWordPop.program width bits) start records
  have ha := PaperFrontWordPop.program_correct bits records state.partition start hm.partition hc.partition hc.cells hw (by omega)
  have haf := PaperMachineFrame.pop_frame bits records state.partition start hm.partition hc.partition hc.cells hw (by omega)
  have ham := part_model bits records state a removed.value.2 hm hc hsize ha.represented ha.closed ha.cells haf
  have first := PaperInitializerMemoCells.pop_frame bits records state.partition start hm.partition hc.partition hc.cells hw (by omega)
  let empty := PaperRecordingCells.emptyCell removed.value.2.members source
  have hb := PaperMemberWordEmpty.meaning_correct bits source a.records removed.value.2.members a.cursor ham.1.partition.members hw (by omega) hs
  let afterRead := PaperLinearPolicy.choose a.cursor a.records.length
  let d := meaning (PaperCertificateWord.certificatePop width bits state.certificate.next ((state.cellNode source).getD 0)
    source v time empty.value) afterRead a.records
  have hd := PaperCertificateWord.pop_correct bits ((state.cellNode source).getD 0) source v time empty.value a.records state.certificate afterRead
    ham.1.certificate ham.2.certificate hw (by omega) (target_bound bits source state hc (PaperMemberWordModel.cell_bound bits source hs))
    hnext (PaperMemberWordModel.cell_bound bits source hs) hv htime
  have middle := PaperRegistrationPart.node_memo bits a.records d.records hd.frame
  have last := PaperRegistrationPart.map_memo (width:=width) bits source
    (if empty.value then none else some (state.certificate.next+1)) d.records d.cursor hw hsize
    (PaperMemberWordModel.cell_bound bits source hs) (by
      intro n h
      split at h
      · cases h
      · cases h;omega)
  simp only [PaperMachineWord.pop,meaning_charge,meaning_bind,
    PaperCellMapWord.read_meaning bits source records state.cellNode c hm.map hw hsize (PaperMemberWordModel.cell_bound bits source hs)]
  rw [hb]
  simp only [meaning]
  exact keeps_trans _ records a.records _ first (keeps_trans _ a.records d.records _ middle last)

end DynamicLexBFS.PaperInitializerMemoMachine
