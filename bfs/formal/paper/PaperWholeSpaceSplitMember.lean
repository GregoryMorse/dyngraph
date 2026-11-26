module
public import PaperWholeSpaceMemberBatch
public import PaperWholeSpaceInstalledSplit

@[expose] public section

/-! S04.space. Lift canonical member links through a full installed split.
The grouping hits are the only registered vertices the partition edit moves.
The outer splice, certificate fork and cell-map writes preserve these links. -/
namespace DynamicLexBFS.PaperWholeSpaceSplitMember
open History PaperHashBuckets PaperWordKeys PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperWholeSpaceRequestStates PaperWholeSpaceMemberInventory PaperIndexedWordFrame
open PaperWholeSpaceFieldSupport

theorem partition_canonical {width : Nat} (bits : Nat) (vertices : List Nat) (source fresh : Nat)
    (hits : List Nat) (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (row : 1<2^bits)
    (hv : ∀ v ∈ hits, PaperMemberWordModel.Vertex bits v)
    (hs : PaperMemberWordModel.Cell bits source) (hf : PaperMemberWordModel.Cell bits fresh)
    (registered : hits ⊆ vertices) (canonical : Canonical bits vertices records) :
    Canonical bits vertices (meaning (PaperWholeSpaceOuterCallers.split width bits source fresh hits) c records).records := by
  let transfer := PaperMemberWordLoops.batch width bits false fresh hits
  let first := meaning transfer c records
  let second := meaning (PaperMemberWordEmpty.program width bits source) first.cursor first.records
  have moved := batch_canonical (width:=width) bits vertices records state.members false fresh hits c
    hm.members hc.members hw row hv hf registered canonical
  have checked := PaperMemberWordLoops.batch_correct (width:=width) bits false fresh hits records state.members c
    hm.members hc.members hw row (fun v h => hv v h) hf
  rw [PaperMemberWordLoops.transfer_source] at checked
  let after := (PaperRecordingCells.transfer fresh hits state.members).value
  have tested := PaperMemberWordEmpty.meaning_correct bits source first.records after first.cursor checked.represented
    hw row hs
  have still : second.records = first.records := congrArg View.records tested
  have outer := PaperOuterWordModel.outer_of_keeps bits records first.records state.outer hm.outer checked.outer
  have kept :=
    PaperWholeSpaceOuterCallers.splice_keeps (width:=width) bits source fresh second.answer second.records state.outer
      second.cursor (fun q => ∃ back address, address<2^bits ∧ q=pack bits (PaperIndexedWordModel.tag back) 1 address)
      (by rw [still]; exact outer) hc.outer hw (PaperMemberWordModel.cell_bound bits source hs)
      (PaperMemberWordModel.cell_bound bits fresh hf) (by
        rintro dir address bound ⟨back,v,hv,eq⟩
        have same := (pack_injective bits _ 0 address _ 1 v (Nat.two_pow_pos bits) bound row hv eq).2.1
        omega)
  have start : Canonical bits vertices second.records := by
    rw [still]
    exact returned _ transfer c records moved
  simpa only [PaperWholeSpaceOuterCallers.split,meaning_charge,meaning_bind] using
    frame_canonical bits vertices second.records _ kept start

theorem member_off_fields (bits : Nat) (size : 7<2^bits) (back : Bool) (address : Nat) (ha : address<2^bits) :
    OffFields bits (pack bits (PaperIndexedWordModel.tag back) 1 address) := by
  rintro ⟨node,field,hn,hf,eq⟩
  have tag := (pack_injective bits _ 1 address 7 node field (by omega) ha hn (by omega) eq).1
  cases back
  · exact (by decide : PaperIndexedWordModel.tag false ≠ 7) tag
  · exact (by decide : PaperIndexedWordModel.tag true ≠ 7) tag

theorem installed_canonical {width : Nat} (bits : Nat) (vertices : List Nat) (source : Nat) (hits : List Nat)
    (pivot time : Nat) (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hm : PaperMachineWord.Rep bits records state) (hc : PaperMachineWord.Closed bits state)
    (hw : 2*bits+3≤width) (size : 7<2^bits) (hs : PaperMemberWordModel.Cell bits source)
    (hv : ∀ v ∈ hits, PaperMemberWordModel.Vertex bits v)
    (hp : pivot<2^bits) (ht : time<2^bits) (hn : state.certificate.next+2<2^bits)
    (registered : hits ⊆ vertices) (canonical : Canonical bits vertices records) :
    Canonical bits vertices (meaning
      (PaperWholeSpaceInstalled.split width bits state.certificate.next state.nextSlot source hits pivot time) c records).records := by
  let start := PaperLinearPolicy.choose c records.length
  let part := meaning (PaperWholeSpaceOuterCallers.split width bits source state.nextSlot hits) start records
  let target := (state.cellNode source).getD 0
  let node := meaning (PaperCertificateWord.fork width bits state.certificate.next target
    (.hit pivot) time (.cell state.nextSlot) (.cell source)) part.cursor part.records
  let map := meaning (PaperCellMapWord.hit width bits source state.nextSlot state.certificate.next) node.cursor node.records
  have hsb := PaperMemberWordModel.cell_bound bits source hs
  have hfb := PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot
  have afterPart := partition_canonical bits vertices source state.nextSlot hits records state.partition start
    hm.partition hc.partition hw (by omega) hv hs hc.slot registered canonical
  have partFrame := PaperWholeSpaceOuterCallers.split_certificate_frame bits source state.nextSlot hits records
    state.partition start hm.partition hc.partition hw (by omega) hv hs hc.slot
  have cert : PaperCertificateWord.Rep bits part.records state.certificate.heap := by
    intro k f hk hf
    rw [partFrame _ ⟨k,f,hk,by omega,rfl⟩]
    exact hm.certificate k f hk hf
  have afterNode := PaperCertificateWord.fork_correct bits target (.hit pivot) time
    (.cell state.nextSlot) (.cell source) part.records state.certificate part.cursor cert hc.certificate
    hw (by omega) (PaperMachineWord.target_bound bits source state hc hsb) hn ht hp hfb hsb
  have first := node_off_fields bits part.records node.records afterNode.frame
  have last := hit_map_off_fields (width:=width) bits source state.nextSlot state.certificate.next
    node.records node.cursor hw size hsb hfb (by omega)
  have frames := keeps_trans (OffFields bits) part.records node.records map.records first last
  have endCanon : Canonical bits vertices map.records :=
    frame_canonical bits vertices part.records map.records (by
      rintro q ⟨back,address,bound,rfl⟩
      exact frames _ (member_off_fields bits size back address bound)) afterPart
  simpa only [PaperWholeSpaceInstalled.split,meaning_charge,meaning_bind,
    PaperCellMapWord.read_meaning bits source records state.cellNode c hm.map hw size hsb,meaning] using endCanon

end DynamicLexBFS.PaperWholeSpaceSplitMember
