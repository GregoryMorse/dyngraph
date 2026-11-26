module
public import PaperWholeSpaceInstalled
public import PaperWholeSpaceOuterPopValid
public import PaperWholeSpaceOuterCallerObservation
public import PaperWholeSpaceFieldSupport

@[expose] public section

namespace DynamicLexBFS.PaperWholeSpaceInstalled
open History PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperMachineWord PaperWholeSpaceFieldSupport

theorem pop_correct {width : Nat} (bits source v time : Nat) (order : List Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state)
    (hl : IndexedLinks.Rep state.partition.outer 0 order)
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) records)
    (hu : NoUnused bits records) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits)
    (htime : time<2^bits) (hnext : state.certificate.next+2<2^bits) :
    let view := meaning (pop width bits state.certificate.next state.nextSlot source v time) c records
    let raw := PaperRecordingStep.machinePop state source v time
    let detached := PaperWholeSpaceOuterCallers.dropped state.partition
    let final := released raw.value detached
    let live := if detached.isSome then order.tail else order
    Correct bits view final ∧
      PaperWholeSpaceOuterCallers.Owns bits view.records final.partition live ∧
      NoUnused bits view.records ∧
      view.words = raw.words + 448*(popRecord state source v time).requests + 128 +
        (if detached.isSome then 128 else 0) ∧
      view.calls = raw.requests + 6*(popRecord state source v time).requests +
        (if detached.isSome then 2 else 0) := by
  let start := PaperLinearPolicy.choose c records.length
  let detached := PaperWholeSpaceOuterCallers.dropped state.partition
  let live := if detached.isSome then order.tail else order
  let removed := PaperRecordingFront.pop state.partition
  let partition := PaperWholeSpaceOuterCallers.releasedState removed.value.2 detached
  let a := meaning (PaperWholeSpaceOuterCallers.pop width bits) start records
  have hsmall : 1<2^bits := by omega
  have hsb := PaperMemberWordModel.cell_bound bits source hs
  have hcore := PaperWholeSpaceOuterCallers.pop_correct bits records state.partition order start
    ⟨hm.partition,hc.partition,hc.cells,hl,ho⟩ hw hsmall
  have ha : PaperWholeSpaceOuterCallers.Owns bits a.records partition live := hcore.2.1
  have haf := PaperWholeSpaceOuterCallers.pop_certificate_frame bits records state.partition start
    hm.partition hc.partition hc.cells hw hsmall
  have ham := part_model bits records state a partition hm hc hsize ha.represented ha.closed ha.cells haf
  let mid := withPart state partition
  let empty := PaperRecordingCells.emptyCell removed.value.2.members source
  have hma : PaperMemberWordModel.Rep bits a.records removed.value.2.members := by
    rw [← PaperWholeSpaceOuterCallers.released_members removed.value.2 detached]
    exact ha.represented.members
  have hb := PaperMemberWordEmpty.meaning_correct bits source a.records removed.value.2.members a.cursor
    hma hw hsmall hs
  let afterRead := PaperLinearPolicy.choose a.cursor a.records.length
  let recorded := popRecord state source v time
  let d := meaning (PaperCertificateWord.certificatePop width bits state.certificate.next ((state.cellNode source).getD 0)
    source v time empty.value) afterRead a.records
  have hd := PaperCertificateWord.pop_correct bits ((state.cellNode source).getD 0) source v time empty.value
    a.records state.certificate afterRead ham.1.certificate ham.2.certificate hw (by omega)
    (target_bound bits source state hc hsb) hnext hsb hv htime
  have hdm := certificate_model bits a.records mid d recorded ham.1 ham.2 hsize hd
  let certState := withCertificate mid recorded.value
  let e := meaning (PaperCellMapWord.pop width bits source state.certificate.next empty.value) d.cursor d.records
  have he := PaperCellMapWord.pop_correct bits source state.certificate.next empty.value d.records state.cellNode
    d.cursor hdm.1.map hdm.2.map hw hsize hsb (by omega)
  have hef := PaperCellMapWord.pop_frames bits source state.certificate.next empty.value d.records certState.certificate.heap
    certState.partition d.cursor hdm.1.certificate hdm.1.partition hw hsize hsb (by omega)
  let final := withMap certState (CertificateCellMap.popMap state.cellNode source state.certificate.next empty.value) state.nextSlot
  have hr : Rep bits e.records final := ⟨hef.2,hef.1,he.1⟩
  have hclosed : Closed bits final :=
    ⟨hdm.2.partition,hdm.2.cells,hdm.2.certificate,he.2.1,hdm.2.counter,hc.slot⟩
  have hdKeep := node_off_fields bits a.records d.records hd.frame
  have heKeep := pop_map_off_fields bits source state.certificate.next empty.value d.records d.cursor hw hsize hsb (by omega)
  have keep := PaperIndexedWordFrame.keeps_trans _ a.records d.records e.records hdKeep heKeep
  have hOwn : PaperWholeSpaceOuterCallers.Owns bits e.records final.partition live :=
    ⟨hr.partition,hclosed.partition,hclosed.cells,ha.live,
      PaperWholeSpaceOuterCallers.support_frame bits (0 :: live) a.records e.records ha.supported
        (outer_of_off_fields bits a.records e.records hsize keep)⟩
  have hFields : NoUnused bits e.records :=
    keep_off_fields bits a.records e.records (keep_tagged bits records a.records hu haf) keep
  have haWords : a.words = removed.words + (if detached.isSome then 128 else 0) := hcore.2.2.1
  have haCalls : a.calls = removed.requests + (if detached.isSome then 2 else 0) := hcore.2.2.2
  have hdWords : d.words = recorded.words + 448*recorded.requests := hd.words
  have hdCalls : d.calls = 7*recorded.requests := hd.calls
  have mapWords : e.words = 64 := he.2.2.1
  have mapCalls : e.calls = 1 := he.2.2.2
  simp only [pop,meaning_charge,meaning_bind,
    PaperCellMapWord.read_meaning bits source records state.cellNode c hm.map hw hsize hsb]
  rw [hb]
  simp only [meaning]
  refine ⟨⟨hr,hclosed,?_⟩,hOwn,hFields,?_,?_⟩
  · change (d.answer,state.nextSlot) = (recorded.value.next,state.nextSlot)
    rw [hd.answer]
    rfl
  · change 64+(a.words+(64+(d.words+(e.words+0))))+64 =
      removed.words+64+recorded.words+64+448*recorded.requests+128+(if detached.isSome then 128 else 0)
    rw [haWords,hdWords,mapWords]
    omega
  · change 1+(a.calls+(1+(d.calls+(e.calls+0)))) =
      removed.requests+1+recorded.requests+2+6*recorded.requests+(if detached.isSome then 2 else 0)
    rw [haCalls,hdCalls,mapCalls]
    omega

end DynamicLexBFS.PaperWholeSpaceInstalled
