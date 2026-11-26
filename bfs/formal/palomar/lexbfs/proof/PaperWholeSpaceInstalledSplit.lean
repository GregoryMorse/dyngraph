module
public import PaperWholeSpaceInstalled
public import PaperWholeSpaceOuterSplit
public import PaperWholeSpaceOuterCallerObservation
public import PaperWholeSpaceFieldSupport

@[expose] public section

namespace DynamicLexBFS.PaperWholeSpaceInstalled
open History PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperMachineWord PaperWholeSpaceFieldSupport

theorem split_correct {width : Nat} (bits source : Nat) (hits pre post : List Nat) (pivot time : Nat)
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state)
    (hl : IndexedLinks.Rep state.partition.outer 0 (pre ++ source :: post))
    (ho : PaperWholeSpaceListRelease.Owned bits 0 (0 :: (pre ++ source :: post)) records)
    (hu : NoUnused bits records) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : ∀ v ∈ hits, PaperMemberWordModel.Vertex bits v)
    (hpivot : pivot<2^bits) (htime : time<2^bits) (hnext : state.certificate.next+2<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+1))
    (hnew : state.nextSlot ∉ 0 :: (pre ++ source :: post)) :
    let view := meaning (split width bits state.certificate.next state.nextSlot source hits pivot time) c records
    let raw := PaperRecordingStep.machineSplit state source hits pivot time
    let dropped := PaperWholeSpaceOuterCallers.splitDrops state.partition source state.nextSlot hits
    let final := released raw.value (if dropped then some source else none)
    let order := pre ++ state.nextSlot :: (if dropped then post else source :: post)
    Correct bits view final ∧
      PaperWholeSpaceOuterCallers.Owns bits view.records final.partition order ∧
      NoUnused bits view.records ∧
      view.words = raw.words + 448*(splitRecord state source pivot time).requests + 192 +
        (if dropped then 128 else 0) ∧
      view.calls = raw.requests + 6*(splitRecord state source pivot time).requests +
        (if dropped then 2 else 0) := by
  let start := PaperLinearPolicy.choose c records.length
  let dropped := PaperWholeSpaceOuterCallers.splitDrops state.partition source state.nextSlot hits
  let moved := PaperRecordingCells.split state.partition source state.nextSlot hits
  let partition := PaperWholeSpaceOuterCallers.releasedState moved.value (if dropped then some source else none)
  let order := pre ++ state.nextSlot :: (if dropped then post else source :: post)
  let a := meaning (PaperWholeSpaceOuterCallers.split width bits source state.nextSlot hits) start records
  have hsmall : 1<2^bits := by omega
  have hsb := PaperMemberWordModel.cell_bound bits source hs
  have hfb := PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot
  have hcore := PaperWholeSpaceOuterCallers.split_correct bits source state.nextSlot hits pre post records
    state.partition start ⟨hm.partition, hc.partition, hc.cells, hl, ho⟩ hw hsmall hv hs hc.slot hnew
  have ha : PaperWholeSpaceOuterCallers.Owns bits a.records partition order := hcore.1
  have haf := PaperWholeSpaceOuterCallers.split_certificate_frame bits source state.nextSlot hits records
    state.partition start hm.partition hc.partition hw hsmall hv hs hc.slot
  have ham := part_model bits records state a partition hm hc hsize ha.represented ha.closed ha.cells haf
  let mid := withPart state partition
  let recorded := splitRecord state source pivot time
  let b := meaning (PaperCertificateWord.fork width bits state.certificate.next ((state.cellNode source).getD 0)
    (.hit pivot) time (.cell state.nextSlot) (.cell source)) a.cursor a.records
  have hb := PaperCertificateWord.fork_correct bits ((state.cellNode source).getD 0) (.hit pivot) time
    (.cell state.nextSlot) (.cell source) a.records state.certificate a.cursor
    ham.1.certificate ham.2.certificate hw (by omega)
    (target_bound bits source state hc hsb) hnext htime hpivot hfb hsb
  have hbm := certificate_model bits a.records mid b recorded ham.1 ham.2 hsize hb
  let certState := withCertificate mid recorded.value
  let d := meaning (PaperCellMapWord.hit width bits source state.nextSlot state.certificate.next) b.cursor b.records
  have hd := PaperCellMapWord.hit_correct bits source state.nextSlot state.certificate.next b.records state.cellNode b.cursor
    hbm.1.map hbm.2.map hw hsize hsb hfb (by omega)
  have hdf := PaperCellMapWord.hit_frames bits source state.nextSlot state.certificate.next b.records
    certState.certificate.heap certState.partition b.cursor hbm.1.certificate hbm.1.partition hw hsize hsb hfb (by omega)
  let final := withMap certState (CertificateCellMap.hitMap state.cellNode source state.nextSlot state.certificate.next) (state.nextSlot+1)
  have hr : Rep bits d.records final := ⟨hdf.2,hdf.1,hd.1⟩
  have hclosed : Closed bits final :=
    ⟨hbm.2.partition,hbm.2.cells,hbm.2.certificate,hd.2.1,hbm.2.counter,hslot⟩
  have hbKeep := node_off_fields bits a.records b.records hb.frame
  have hdKeep := hit_map_off_fields bits source state.nextSlot state.certificate.next b.records b.cursor hw hsize hsb hfb (by omega)
  have keep := PaperIndexedWordFrame.keeps_trans _ a.records b.records d.records hbKeep hdKeep
  have hOwn : PaperWholeSpaceOuterCallers.Owns bits d.records final.partition order :=
    ⟨hr.partition,hclosed.partition,hclosed.cells,ha.live,
      PaperWholeSpaceOuterCallers.support_frame bits (0 :: order) a.records d.records ha.supported
        (outer_of_off_fields bits a.records d.records hsize keep)⟩
  have hFields : NoUnused bits d.records :=
    keep_off_fields bits a.records d.records (keep_tagged bits records a.records hu haf) keep
  have haWords : a.words = moved.words + (if dropped then 128 else 0) := hcore.2.1
  have haCalls : a.calls = moved.requests + (if dropped then 2 else 0) := hcore.2.2
  have hbWords : b.words = recorded.words + 448*recorded.requests := hb.words
  have hbCalls : b.calls = 7*recorded.requests := hb.calls
  have mapWords : d.words = 128 := hd.2.2.1
  have mapCalls : d.calls = 2 := hd.2.2.2
  simp only [split, meaning_charge, meaning_bind,
    PaperCellMapWord.read_meaning bits source records state.cellNode c hm.map hw hsize hsb, meaning]
  refine ⟨⟨hr,hclosed,?_⟩,hOwn,hFields,?_,?_⟩
  · change (b.answer,state.nextSlot+1) = (recorded.value.next,state.nextSlot+1)
    rw [hb.answer]
    rfl
  · change 64+(a.words+(b.words+(d.words+0)))+64 =
      moved.words+recorded.words+64+448*recorded.requests+192+(if dropped then 128 else 0)
    rw [haWords,hbWords,mapWords]
    omega
  · change 1+(a.calls+(b.calls+(d.calls+0))) =
      moved.requests+recorded.requests+3+6*recorded.requests+(if dropped then 2 else 0)
    rw [haCalls,hbCalls,mapCalls]
    omega

end DynamicLexBFS.PaperWholeSpaceInstalled
