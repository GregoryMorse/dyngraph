module
public import PaperWholeSpacePartitionFrame
public import PaperWholeSpaceInstalledSplit
public import PaperWholeSpaceInstalledPop

@[expose] public section

set_option maxRecDepth 2048

/-! LEX:thm:correct and S04.space. The release-aware pop and split
preserve both disjoint scratch key ranges. -/
namespace DynamicLexBFS.PaperWholeSpaceScratch
open History PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperIndexedWordFrame
open PaperMachineWord PaperWholeSpaceFieldSupport

theorem installed_split {width : Nat} (bits source : Nat) (hits : List Nat) (pivot time : Nat) (records : List Entry)
    (state : CertificateMachine.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (size : 7<2^bits) (hs : PaperMemberWordModel.Cell bits source)
    (hv : ∀ v∈hits,PaperMemberWordModel.Vertex bits v) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (next : state.certificate.next+2<2^bits) :
    Frame bits records (meaning (PaperWholeSpaceInstalled.split width bits state.certificate.next state.nextSlot
      source hits pivot time) c records).records := by
  let start := PaperLinearPolicy.choose c records.length
  let a := meaning (PaperWholeSpaceOuterCallers.split width bits source state.nextSlot hits) start records
  have sourceBound := PaperMemberWordModel.cell_bound bits source hs
  have freshBound := PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot
  have first := released_split_frame bits source state.nextSlot hits records state.partition start hm.partition hc.partition
    hw (by omega) hv hs hc.slot
  have tags := PaperWholeSpaceOuterCallers.split_certificate_frame bits source state.nextSlot hits records state.partition
    start hm.partition hc.partition hw (by omega) hv hs hc.slot
  have nodeRep := PaperMachineFrame.node_rep bits records a.records state.certificate.heap hm.certificate (by omega) tags
  let b := meaning (PaperCertificateWord.fork width bits state.certificate.next ((state.cellNode source).getD 0)
    (.hit pivot) time (.cell state.nextSlot) (.cell source)) a.cursor a.records
  have node := PaperCertificateWord.fork_correct bits ((state.cellNode source).getD 0) (.hit pivot) time
    (.cell state.nextSlot) (.cell source) a.records state.certificate a.cursor nodeRep hc.certificate
    hw (by omega) (target_bound bits source state hc sourceBound) next htime hpivot freshBound sourceBound
  have bFrame := node_off_fields bits a.records b.records node.frame
  have map := hit_map_off_fields bits source state.nextSlot state.certificate.next b.records b.cursor
    hw size sourceBound freshBound (by omega)
  simp only [PaperWholeSpaceInstalled.split,meaning_charge,meaning_bind,
    PaperCellMapWord.read_meaning bits source records state.cellNode c hm.map hw size sourceBound,meaning]
  exact keeps_trans _ records a.records _ first (fun q h =>
    (map q (off_fields bits q size h)).trans (bFrame q (off_fields bits q size h)))

theorem installed_pop {width : Nat} (bits source v time : Nat) (records : List Entry) (state : CertificateMachine.State Nat)
    (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (size : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits) (htime : time<2^bits)
    (next : state.certificate.next+2<2^bits) :
    Frame bits records (meaning (PaperWholeSpaceInstalled.pop width bits state.certificate.next state.nextSlot source v time)
      c records).records := by
  let start := PaperLinearPolicy.choose c records.length
  let a := meaning (PaperWholeSpaceOuterCallers.pop width bits) start records
  let empty := meaning (PaperMemberWordEmpty.program width bits source) a.cursor a.records
  have sourceBound := PaperMemberWordModel.cell_bound bits source hs
  have first := released_pop_frame bits records state.partition start hm.partition hc.partition hc.cells hw (by omega)
  have tags := PaperWholeSpaceOuterCallers.pop_certificate_frame bits records state.partition
    start hm.partition hc.partition hc.cells hw (by omega)
  have nodeRep := PaperMachineFrame.node_rep bits records a.records state.certificate.heap hm.certificate (by omega) tags
  let b := meaning (PaperCertificateWord.certificatePop width bits state.certificate.next ((state.cellNode source).getD 0)
    source v time empty.answer) empty.cursor a.records
  have node := PaperCertificateWord.pop_correct bits ((state.cellNode source).getD 0) source v time empty.answer a.records
    state.certificate empty.cursor nodeRep hc.certificate hw (by omega) (target_bound bits source state hc sourceBound)
    next sourceBound hv htime
  have bFrame := node_off_fields bits a.records b.records node.frame
  have map := pop_map_off_fields bits source state.certificate.next empty.answer b.records b.cursor
    hw size sourceBound (by omega)
  simp only [PaperWholeSpaceInstalled.pop,meaning_charge,meaning_bind,
    PaperCellMapWord.read_meaning bits source records state.cellNode c hm.map hw size sourceBound,meaning]
  change Frame bits records
    (meaning (PaperCellMapWord.pop width bits source state.certificate.next empty.answer) b.cursor b.records).records
  exact keeps_trans _ records a.records _ first (fun q h =>
    (map q (off_fields bits q size h)).trans (bFrame q (off_fields bits q size h)))

end DynamicLexBFS.PaperWholeSpaceScratch
