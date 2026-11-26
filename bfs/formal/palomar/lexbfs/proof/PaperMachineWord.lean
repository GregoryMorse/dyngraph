module
public import PaperMachineFrame

@[expose] public section

/-! Actual certificate-machine composition over one dictionary. Only scalar
registers and source input lists occur in executable parameters. -/
namespace DynamicLexBFS.PaperMachineWord
open History PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperVerifierMeter

structure Rep (bits : Nat) (records : List Entry) (state : CertificateMachine.State Nat) : Prop where
  partition : PaperOuterWordModel.Rep bits records state.partition
  certificate : PaperCertificateWord.Rep bits records state.certificate.heap
  map : PaperCellMapWord.Rep bits records state.cellNode

structure Closed (bits : Nat) (state : CertificateMachine.State Nat) : Prop where
  partition : PaperOuterWordModel.Closed bits state.partition
  cells : PaperCellWordRange.Cells bits state.partition.outer
  certificate : PaperCertificateWord.Closed bits state.certificate.heap
  map : PaperCellMapWord.Closed bits state.cellNode
  counter : state.certificate.next<2^bits
  slot : PaperMemberWordModel.Cell bits state.nextSlot

def withPart (state : CertificateMachine.State Nat) (part : IndexedRefinement.State Nat) : CertificateMachine.State Nat :=
  ⟨part,state.certificate,state.cellNode,state.nextSlot⟩

def withCertificate (state : CertificateMachine.State Nat) (cert : CertificateRecord.State Nat) : CertificateMachine.State Nat :=
  ⟨state.partition,cert,state.cellNode,state.nextSlot⟩

def withMap (state : CertificateMachine.State Nat) (map : CertificateCellMap.Map) (slot : Nat) : CertificateMachine.State Nat :=
  ⟨state.partition,state.certificate,map,slot⟩

theorem part_model {α : Type} (bits : Nat) (records : List Entry) (state : CertificateMachine.State Nat)
    (view : View α) (part : IndexedRefinement.State Nat) (hm : Rep bits records state) (hc : Closed bits state) (hsize : 7<2^bits)
    (hp : PaperOuterWordModel.Rep bits view.records part) (hd : PaperOuterWordModel.Closed bits part)
    (hr : PaperCellWordRange.Cells bits part.outer) (hf : PaperMachineFrame.Frame bits records view.records) :
    Rep bits view.records (withPart state part) ∧ Closed bits (withPart state part) :=
  ⟨⟨hp,PaperMachineFrame.node_rep bits records view.records state.certificate.heap hm.certificate (by omega) hf,
    PaperMachineFrame.map_rep bits records view.records state.cellNode hm.map hsize hf⟩,
    ⟨hd,hr,hc.certificate,hc.map,hc.counter,hc.slot⟩⟩

theorem certificate_model (bits : Nat) (records : List Entry) (state : CertificateMachine.State Nat)
    (view : View Nat) (out : Result (CertificateRecord.State Nat)) (hm : Rep bits records state) (hc : Closed bits state)
    (hsize : 7<2^bits) (hp : PaperCertificateWord.Matches bits records view out) :
    Rep bits view.records (withCertificate state out.value) ∧ Closed bits (withCertificate state out.value) :=
  ⟨⟨PaperCertificateWord.frame_partition bits records view.records state.partition (by omega) hm.partition hp.frame,
    hp.represented,PaperCellMapWord.node_frame bits records view.records state.cellNode hm.map hsize hp.frame⟩,
    ⟨hc.partition,hc.cells,hp.closed,hc.map,hp.counter,hc.slot⟩⟩

theorem target_bound (bits source : Nat) (state : CertificateMachine.State Nat) (hc : Closed bits state) (hs : source<2^bits) :
    (state.cellNode source).getD 0<2^bits := by
  cases ho : state.cellNode source with
  | none => exact Nat.two_pow_pos bits
  | some target => exact hc.map source target hs ho

def pop (width bits next slot source v time : Nat) : Program width (Nat × Nat) :=
  charge 64 (bind (PaperCellMapWord.read width bits source) (fun found =>
    bind (PaperFrontWordPop.program width bits) (fun _ =>
      bind (PaperMemberWordEmpty.program width bits source) (fun empty =>
        bind (PaperCertificateWord.certificatePop width bits next (found.getD 0) source v time empty) (fun fresh =>
          bind (PaperCellMapWord.pop width bits source next empty) (fun _ => .halt (fresh,slot) 0))))))

def split (width bits next slot source : Nat) (hits : List Nat) (pivot time : Nat) : Program width (Nat × Nat) :=
  charge 64 (bind (PaperCellMapWord.read width bits source) (fun found =>
    bind (PaperOuterWordProgram.split width bits source slot hits) (fun _ =>
      bind (PaperCertificateWord.fork width bits next (found.getD 0) (.hit pivot) time (.cell slot) (.cell source)) (fun fresh =>
        bind (PaperCellMapWord.hit width bits source slot next) (fun _ => .halt (fresh,slot+1) 0)))))

def popRecord (state : CertificateMachine.State Nat) (source v time : Nat) :=
  let removed := PaperRecordingFront.pop state.partition
  let empty := PaperRecordingCells.emptyCell removed.value.2.members source
  PaperRecordingStep.certificatePop state.certificate ((state.cellNode source).getD 0) source v time empty.value

def splitRecord (state : CertificateMachine.State Nat) (source pivot time : Nat) :=
  PaperRecordingStep.fork state.certificate ((state.cellNode source).getD 0) (.hit pivot) time
    (.cell state.nextSlot) (.cell source)

structure Correct (bits : Nat) (view : View (Nat × Nat)) (state : CertificateMachine.State Nat) : Prop where
  represented : Rep bits view.records state
  closed : Closed bits state
  answer : view.answer=(state.certificate.next,state.nextSlot)

theorem split_correct {width : Nat} (bits source : Nat) (hits : List Nat) (pivot time : Nat) (records : List Entry)
    (state : CertificateMachine.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hs : PaperMemberWordModel.Cell bits source)
    (hv : ∀ v,v∈hits → PaperMemberWordModel.Vertex bits v) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2<2^bits) (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+1)) :
    let p := split width bits state.certificate.next state.nextSlot source hits pivot time
    let view := meaning p c records
    Correct bits view (PaperRecordingStep.machineSplit state source hits pivot time).value ∧
    view.words=(PaperRecordingStep.machineSplit state source hits pivot time).words+448*(splitRecord state source pivot time).requests+192 ∧
    view.calls=(PaperRecordingStep.machineSplit state source hits pivot time).requests+6*(splitRecord state source pivot time).requests := by
  let start := PaperLinearPolicy.choose c records.length
  let moved := PaperRecordingCells.split state.partition source state.nextSlot hits
  let a := meaning (PaperOuterWordProgram.split width bits source state.nextSlot hits) start records
  have ha := PaperOuterWordProgram.split_correct bits source state.nextSlot hits records state.partition start hm.partition hc.partition hw
    (by omega) hv hs hc.slot
  have haf := PaperMachineFrame.split_frame bits source state.nextSlot hits records state.partition start hm.partition hc.partition hw
    (by omega) hv hs hc.slot
  have ham := part_model bits records state a moved.value hm hc hsize ha.represented ha.closed
    (PaperCellWordRange.split_cells bits source state.nextSlot hits state.partition hc.cells hs hc.slot) haf
  let mid := withPart state moved.value
  let b := meaning (PaperCertificateWord.fork width bits state.certificate.next ((state.cellNode source).getD 0)
    (.hit pivot) time (.cell state.nextSlot) (.cell source)) a.cursor a.records
  have hb := PaperCertificateWord.fork_correct bits ((state.cellNode source).getD 0) (.hit pivot) time (.cell state.nextSlot) (.cell source)
    a.records state.certificate a.cursor ham.1.certificate ham.2.certificate hw (by omega)
    (target_bound bits source state hc (PaperMemberWordModel.cell_bound bits source hs)) hnext htime hpivot
    (PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot) (PaperMemberWordModel.cell_bound bits source hs)
  have hbm := certificate_model bits a.records mid b (splitRecord state source pivot time) ham.1 ham.2 hsize hb
  let certState := withCertificate mid (splitRecord state source pivot time).value
  let d := meaning (PaperCellMapWord.hit width bits source state.nextSlot state.certificate.next) b.cursor b.records
  have hd := PaperCellMapWord.hit_correct bits source state.nextSlot state.certificate.next b.records state.cellNode b.cursor
    hbm.1.map hbm.2.map hw hsize (PaperMemberWordModel.cell_bound bits source hs)
    (PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot) (by omega)
  have hdf := PaperCellMapWord.hit_frames bits source state.nextSlot state.certificate.next b.records certState.certificate.heap
    certState.partition b.cursor hbm.1.certificate hbm.1.partition hw hsize (PaperMemberWordModel.cell_bound bits source hs)
    (PaperMemberWordModel.cell_bound bits state.nextSlot hc.slot) (by omega)
  have hr : Rep bits d.records (withMap certState (CertificateCellMap.hitMap state.cellNode source state.nextSlot state.certificate.next) (state.nextSlot+1)) :=
    ⟨hdf.2,hdf.1,hd.1⟩
  have hclosed : Closed bits (withMap certState (CertificateCellMap.hitMap state.cellNode source state.nextSlot state.certificate.next) (state.nextSlot+1)) :=
    ⟨hbm.2.partition,hbm.2.cells,hbm.2.certificate,hd.2.1,hbm.2.counter,hslot⟩
  simp only [split,meaning_charge,meaning_bind,
    PaperCellMapWord.read_meaning bits source records state.cellNode c hm.map hw hsize (PaperMemberWordModel.cell_bound bits source hs),meaning]
  refine ⟨⟨hr,hclosed,?_⟩,?_,?_⟩
  · change (b.answer,state.nextSlot+1)=((splitRecord state source pivot time).value.next,state.nextSlot+1)
    rw [hb.answer]
    rfl
  · change 64+(a.words+(b.words+(d.words+0)))+64=
      moved.words+(splitRecord state source pivot time).words+64+448*(splitRecord state source pivot time).requests+192
    rw [ha.words,hb.words,hd.2.2.1]
    dsimp only [moved,splitRecord]
    omega
  · change 1+(a.calls+(b.calls+(d.calls+0)))=
      moved.requests+(splitRecord state source pivot time).requests+3+6*(splitRecord state source pivot time).requests
    rw [ha.calls,hb.calls,hd.2.2.2]
    dsimp only [moved,splitRecord]
    omega

theorem pop_correct {width : Nat} (bits source v time : Nat) (records : List Entry) (state : CertificateMachine.State Nat)
    (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits) (htime : time<2^bits) (hnext : state.certificate.next+2<2^bits) :
    let p := pop width bits state.certificate.next state.nextSlot source v time
    let view := meaning p c records
    Correct bits view (PaperRecordingStep.machinePop state source v time).value ∧
    view.words=(PaperRecordingStep.machinePop state source v time).words+448*(popRecord state source v time).requests+128 ∧
    view.calls=(PaperRecordingStep.machinePop state source v time).requests+6*(popRecord state source v time).requests := by
  let start := PaperLinearPolicy.choose c records.length
  let removed := PaperRecordingFront.pop state.partition
  let a := meaning (PaperFrontWordPop.program width bits) start records
  have ha := PaperFrontWordPop.program_correct bits records state.partition start hm.partition hc.partition hc.cells hw (by omega)
  have haf := PaperMachineFrame.pop_frame bits records state.partition start hm.partition hc.partition hc.cells hw (by omega)
  have ham := part_model bits records state a removed.value.2 hm hc hsize ha.represented ha.closed ha.cells haf
  let mid := withPart state removed.value.2
  let empty := PaperRecordingCells.emptyCell removed.value.2.members source
  have hb := PaperMemberWordEmpty.meaning_correct bits source a.records removed.value.2.members a.cursor ham.1.partition.members hw (by omega) hs
  let afterRead := PaperLinearPolicy.choose a.cursor a.records.length
  let d := meaning (PaperCertificateWord.certificatePop width bits state.certificate.next ((state.cellNode source).getD 0)
    source v time empty.value) afterRead a.records
  have hd := PaperCertificateWord.pop_correct bits ((state.cellNode source).getD 0) source v time empty.value a.records state.certificate afterRead
    ham.1.certificate ham.2.certificate hw (by omega) (target_bound bits source state hc (PaperMemberWordModel.cell_bound bits source hs))
    hnext (PaperMemberWordModel.cell_bound bits source hs) hv htime
  have hdm := certificate_model bits a.records mid d (popRecord state source v time) ham.1 ham.2 hsize hd
  let certState := withCertificate mid (popRecord state source v time).value
  let e := meaning (PaperCellMapWord.pop width bits source state.certificate.next empty.value) d.cursor d.records
  have he := PaperCellMapWord.pop_correct bits source state.certificate.next empty.value d.records state.cellNode d.cursor
    hdm.1.map hdm.2.map hw hsize (PaperMemberWordModel.cell_bound bits source hs) (by omega)
  have hef := PaperCellMapWord.pop_frames bits source state.certificate.next empty.value d.records certState.certificate.heap
    certState.partition d.cursor hdm.1.certificate hdm.1.partition hw hsize (PaperMemberWordModel.cell_bound bits source hs) (by omega)
  have hr : Rep bits e.records (withMap certState (CertificateCellMap.popMap state.cellNode source state.certificate.next empty.value) state.nextSlot) :=
    ⟨hef.2,hef.1,he.1⟩
  have hclosed : Closed bits (withMap certState (CertificateCellMap.popMap state.cellNode source state.certificate.next empty.value) state.nextSlot) :=
    ⟨hdm.2.partition,hdm.2.cells,hdm.2.certificate,he.2.1,hdm.2.counter,hc.slot⟩
  simp only [pop,meaning_charge,meaning_bind,
    PaperCellMapWord.read_meaning bits source records state.cellNode c hm.map hw hsize (PaperMemberWordModel.cell_bound bits source hs)]
  rw [hb]
  simp only [meaning]
  refine ⟨⟨hr,hclosed,?_⟩,?_,?_⟩
  · change (d.answer,state.nextSlot)=((popRecord state source v time).value.next,state.nextSlot)
    rw [hd.answer]
    rfl
  · change 64+(a.words+(64+(d.words+(e.words+0))))+64=
      removed.words+64+(popRecord state source v time).words+64+448*(popRecord state source v time).requests+128
    rw [ha.words,hd.words,he.2.2.1]
    dsimp only [removed,empty,popRecord]
    omega
  · change 1+(a.calls+(1+(d.calls+(e.calls+0))))=
      removed.requests+1+(popRecord state source v time).requests+2+6*(popRecord state source v time).requests
    rw [ha.calls,hd.calls,he.2.2.2]
    dsimp only [removed,empty,popRecord]
    omega

theorem fork_counter (state : CertificateRecord.State Nat) (target : Nat) (kind : Kind Nat) (time : Nat)
    (left right : CertificateRecord.Child Nat) :
    (PaperRecordingStep.fork state target kind time left right).value.next≤state.next+2 := by
  cases ho : state.heap target <;> simp only [PaperRecordingStep.fork,ho] <;> omega

theorem split_counters (state : CertificateMachine.State Nat) (source : Nat) (hits : List Nat) (pivot time : Nat) :
    (PaperRecordingStep.machineSplit state source hits pivot time).value.certificate.next≤state.certificate.next+2 ∧
    (PaperRecordingStep.machineSplit state source hits pivot time).value.nextSlot=state.nextSlot+1 :=
  ⟨fork_counter state.certificate ((state.cellNode source).getD 0) (.hit pivot) time (.cell state.nextSlot) (.cell source),rfl⟩

theorem split_bounds {width : Nat} (bits source : Nat) (hits : List Nat) (pivot time : Nat) (records : List Entry)
    (state : CertificateMachine.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (hsize : 7<2^bits) (hs : PaperMemberWordModel.Cell bits source)
    (hv : ∀ v,v∈hits → PaperMemberWordModel.Vertex bits v) (hpivot : pivot<2^bits) (htime : time<2^bits)
    (hnext : state.certificate.next+2<2^bits) (hslot : PaperMemberWordModel.Cell bits (state.nextSlot+1)) :
    let p := split width bits state.certificate.next state.nextSlot source hits pivot time
    (meaning p c records).words≤4096*(hits.length+1) ∧ (meaning p c records).calls≤64*(hits.length+1) := by
  have ht := split_correct bits source hits pivot time records state c hm hc hw hsize hs hv hpivot htime hnext hslot
  have hp := PaperOuterWordCost.split_bounds state.partition source state.nextSlot hits
  have hn := PaperCertificateWord.source_bounds state.certificate ((state.cellNode source).getD 0) (.hit pivot) time (.cell state.nextSlot) (.cell source) (.cell 0) 0 0 false
  dsimp only
  rw [ht.2.1,ht.2.2]
  change (PaperRecordingCells.split state.partition source state.nextSlot hits).words+(splitRecord state source pivot time).words+64+448*(splitRecord state source pivot time).requests+192≤4096*(hits.length+1) ∧
    (PaperRecordingCells.split state.partition source state.nextSlot hits).requests+(splitRecord state source pivot time).requests+3+6*(splitRecord state source pivot time).requests≤64*(hits.length+1)
  change (splitRecord state source pivot time).words≤256 ∧ (splitRecord state source pivot time).requests≤4 ∧ _ at hn
  omega

theorem pop_bounds {width : Nat} (bits source v time : Nat) (records : List Entry) (state : CertificateMachine.State Nat)
    (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (hsize : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits) (htime : time<2^bits) (hnext : state.certificate.next+2<2^bits) :
    let p := pop width bits state.certificate.next state.nextSlot source v time
    (meaning p c records).words≤4096 ∧ (meaning p c records).calls≤64 := by
  have ht := pop_correct bits source v time records state c hm hc hw hsize hs hv htime hnext
  have hp := PaperFrontWordPop.source_bounds state.partition
  have hn := PaperCertificateWord.source_bounds state.certificate ((state.cellNode source).getD 0) .root time (.cell 0) (.cell 0) (.cell 0) source v
    (PaperRecordingCells.emptyCell (PaperRecordingFront.pop state.partition).value.2.members source).value
  dsimp only
  rw [ht.2.1,ht.2.2]
  change (PaperRecordingFront.pop state.partition).words+64+(popRecord state source v time).words+64+448*(popRecord state source v time).requests+128≤4096 ∧
    (PaperRecordingFront.pop state.partition).requests+1+(popRecord state source v time).requests+2+6*(popRecord state source v time).requests≤64
  have hnr : (popRecord state source v time).words≤256 ∧ (popRecord state source v time).requests≤4 := ⟨hn.2.2.2.2.1,hn.2.2.2.2.2⟩
  omega

end DynamicLexBFS.PaperMachineWord
