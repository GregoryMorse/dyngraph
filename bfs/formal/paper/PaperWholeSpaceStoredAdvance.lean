module
public import PaperWholeSpaceStoredModel
public import PaperWholeSpaceSweepRefine

@[expose] public section

set_option maxRecDepth 2048

/-! S02.correct and S04.space. The installed pop, indexed row read and
release-aware sweep compose on the four actual returned banks. The graph
model supplies the outgoing neighbors and their distinctness. -/
namespace DynamicLexBFS.PaperWholeSpaceStoredStep
open History CertificateHeap PaperBankProgram PaperStoredSearchRead PaperHashBuckets PaperLinearCursor
open PaperStoredSearchPop (withBase base_post)

theorem advance_correct_with_domains {width : Nat} (bits source v time : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (E : Nat → Nat → Bool)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (h : StoredRep bits records state graph order) (model : CertificateMachine.Model state.base cells order shape)
    (front : (IndexedFront.peek state.base.partition).1=some (source,v))
    (closed : PaperRowWordModel.Closed bits graph.outgoing) (hg : PaperGraphIndex.Model E graph)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits) (ht : time<2^bits)
    (labels : ∀ u ∈ PaperFirstHitPass.neighbors graph.outgoing v, PaperMemberWordModel.Vertex bits u)
    (hn : state.base.certificate.next+2*(PaperFirstHitPass.neighbors graph.outgoing v).length+4<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+(PaperFirstHitPass.neighbors graph.outgoing v).length+1)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let p := popped state source v time
    let groups := NeighborGroups.groups p.base.partition.members.owner (succ v)
    let changed := advanced succ state source v time
    let view := meaning (advance width bits state.base.certificate.next state.base.nextSlot source v time
      (PaperRowWordModel.native graph.outgoing)) records cursors
    let newCells := NeighborSweep.loopCells groups p.base.nextSlot (IndexedOwners.eraseMembers cells source v)
    ∃ newOrder newShape,
      StoredRep bits view.records changed graph newOrder ∧ CertificateMachine.Model changed.base newCells newOrder newShape ∧
      Equiv (interpret newCells newShape) (History.step E v time (interpret cells shape)) ∧
      view.answer=(changed.base.certificate.next,changed.base.nextSlot) ∧
      view.words≤4194304*((succ v).length+1) ∧ view.calls≤1024*((succ v).length+1) ∧
      (PaperWholeSpaceScratch.Empty bits (records .certificate) →
        PaperWholeSpaceScratch.Empty bits (view.records .certificate)) ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (view.records .certificate) := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  change state.base.certificate.next+2*(succ v).length+4<2^bits at hn
  let p := popped state source v time
  let live := if (PaperWholeSpaceOuterCallers.dropped state.base.partition).isSome then order.tail else order
  let gone := IndexedOwners.eraseMembers cells source v
  let a := meaning (pop width bits state.base.certificate.next state.base.nextSlot source v time) records cursors
  have pa := pop_correct_with_domains (width:=width) bits source v time order records cursors state graph h hw size hs hv ht (by omega)
  obtain ⟨popShape,popModel,popHistory⟩ := popped_model state source v time cells order shape model front pa.1.live
  have inputs := PaperGraphRead.row_inputs graph E hg
  obtain ⟨rows,rowModel,_⟩ := hg.1
  let b := meaning (PaperStoredSearchRead.read width bits v .outgoing (PaperRowWordModel.native graph.outgoing)) a.records a.cursors
  have read := read_correct (width:=width) bits v .outgoing a.records a.cursors graph.outgoing rows
    pa.1.word.outgoing closed rowModel (by omega) hv
  have repB : StoredRep bits b.records p graph live := by
    have kept : b.records = a.records := read.2.1
    rw [kept]
    exact pa.1
  let groups := NeighborGroups.groups p.base.partition.members.owner (succ v)
  let pRefine := PaperWholeSpaceSweep.refine width bits p.base.certificate.next p.base.nextSlot (succ v) v time
  let single := PaperRequestProgram.meaning pRefine (b.cursors .certificate) (b.records .certificate)
  let c := meaning (lift .certificate pRefine) b.records b.cursors
  have headroom := PaperRefineWord.pop_counters state.base source v time
  have node : p.base.certificate.next+2*(succ v).length+2<2^bits := by
    have old : p.base.certificate.next≤state.base.certificate.next+2 := headroom.1
    omega
  have slotRoom : PaperMemberWordModel.Cell bits (p.base.nextSlot+(succ v).length+1) := hslot
  obtain ⟨outOrder,outShape,swept,semantic,owned,legal,history,words,calls,keepsScratch,keepsCertificate⟩ :=
    PaperWholeSpaceSweep.refine_correct_with_domains (width:=width) bits (succ v) v time (b.records .certificate) p.base
      (b.cursors .certificate) gone live popShape (E v) popModel (inputs.1 v) (inputs.2.1 v)
      repB.word.certificate repB.word.closed repB.owned repB.legal hw size labels hv ht node slotRoom
  let changed := advanced succ state source v time
  have post : Post bits c.records changed graph :=
    base_post bits b.records p graph repB.word (PaperWholeSpaceSweep.result groups v time p.base) single.records
      swept.represented swept.closed
  have certC : c.records .certificate=single.records := by
    simp only [c,meaning_lift,put,ite_true,single]
  have packed : StoredRep bits c.records changed graph outOrder :=
    ⟨post,semantic.partition.outer,certC.symm ▸ owned,certC.symm ▸ legal⟩
  have nextReply : c.answer=(changed.base.certificate.next,changed.base.nextSlot) := swept.answer
  have cWords : c.words≤65536*((succ v).length+1)+128 := by
    change single.words+128≤_
    have used : single.words≤65536*((succ v).length+1) := words
    omega
  have cCalls : c.calls≤256*((succ v).length+1)+1 := by
    change single.calls+1≤_
    have used : single.calls≤256*((succ v).length+1) := calls
    omega
  have assembled : meaning (advance width bits state.base.certificate.next state.base.nextSlot source v time
        (PaperRowWordModel.native graph.outgoing)) records cursors =
      ⟨c.answer,c.records,c.cursors,a.words+(b.words+c.words)+128,a.calls+(b.calls+c.calls)⟩ := by
    simp only [advance,meaning_charge,meaning_bind]
    rw [pa.2.1,read.1] <;> rfl
  dsimp only
  rw [assembled]
  refine ⟨outOrder,outShape,packed,semantic,?_,nextReply,?_,?_,?_,?_⟩
  · have afterPop : interpret gone popShape = History.pop v time (interpret cells shape) := popHistory
    rw [afterPop] at history
    exact history
  · change a.words+(b.words+c.words)+128≤4194304*((succ v).length+1)
    have aWords : a.words≤8192 := pa.2.2.1
    have bWords : b.words≤2097152*((succ v).length+1) := read.2.2.2.1
    omega
  · change a.calls+(b.calls+c.calls)≤1024*((succ v).length+1)
    have aCalls : a.calls≤128 := pa.2.2.2.1
    have bCalls : b.calls=3 := read.2.2.2.2
    omega
  · intro clean
    have cleanA : PaperWholeSpaceScratch.Empty bits (a.records .certificate) :=
      PaperWholeSpaceScratch.transport bits (records .certificate) (a.records .certificate) clean pa.2.2.2.2.1
    have cleanB : PaperWholeSpaceScratch.Empty bits (b.records .certificate) := by
      rw [show b.records=a.records from read.2.1]
      exact cleanA
    rw [certC]
    exact keepsScratch cleanB
  · have front : PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (b.records .certificate) := by
      rw [show b.records=a.records from read.2.1]
      exact pa.2.2.2.2.2
    rw [certC]
    exact PaperIndexedWordFrame.keeps_trans _ (records .certificate) (b.records .certificate) _ front keepsCertificate

theorem advance_correct_with_scratch {width : Nat} (bits source v time : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (E : Nat → Nat → Bool)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (h : StoredRep bits records state graph order) (model : CertificateMachine.Model state.base cells order shape)
    (front : (IndexedFront.peek state.base.partition).1=some (source,v))
    (closed : PaperRowWordModel.Closed bits graph.outgoing) (hg : PaperGraphIndex.Model E graph)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits) (ht : time<2^bits)
    (labels : ∀ u ∈ PaperFirstHitPass.neighbors graph.outgoing v, PaperMemberWordModel.Vertex bits u)
    (hn : state.base.certificate.next+2*(PaperFirstHitPass.neighbors graph.outgoing v).length+4<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+(PaperFirstHitPass.neighbors graph.outgoing v).length+1)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let p := popped state source v time
    let groups := NeighborGroups.groups p.base.partition.members.owner (succ v)
    let changed := advanced succ state source v time
    let view := meaning (advance width bits state.base.certificate.next state.base.nextSlot source v time
      (PaperRowWordModel.native graph.outgoing)) records cursors
    let newCells := NeighborSweep.loopCells groups p.base.nextSlot (IndexedOwners.eraseMembers cells source v)
    ∃ newOrder newShape,
      StoredRep bits view.records changed graph newOrder ∧ CertificateMachine.Model changed.base newCells newOrder newShape ∧
      Equiv (interpret newCells newShape) (History.step E v time (interpret cells shape)) ∧
      view.answer=(changed.base.certificate.next,changed.base.nextSlot) ∧
      view.words≤4194304*((succ v).length+1) ∧ view.calls≤1024*((succ v).length+1) ∧
      (PaperWholeSpaceScratch.Empty bits (records .certificate) →
        PaperWholeSpaceScratch.Empty bits (view.records .certificate)) := by
  obtain ⟨outOrder,outShape,rep,semantic,history,reply,words,calls,scratch,_⟩ := advance_correct_with_domains
    (width:=width) bits source v time records cursors state graph E cells order shape h model front
    closed hg hw size hs hv ht labels hn hslot
  exact ⟨outOrder,outShape,rep,semantic,history,reply,words,calls,scratch⟩

theorem advance_correct {width : Nat} (bits source v time : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (E : Nat → Nat → Bool)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (h : StoredRep bits records state graph order) (model : CertificateMachine.Model state.base cells order shape)
    (front : (IndexedFront.peek state.base.partition).1=some (source,v))
    (closed : PaperRowWordModel.Closed bits graph.outgoing) (hg : PaperGraphIndex.Model E graph)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits) (ht : time<2^bits)
    (labels : ∀ u ∈ PaperFirstHitPass.neighbors graph.outgoing v, PaperMemberWordModel.Vertex bits u)
    (hn : state.base.certificate.next+2*(PaperFirstHitPass.neighbors graph.outgoing v).length+4<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+(PaperFirstHitPass.neighbors graph.outgoing v).length+1)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let p := popped state source v time
    let groups := NeighborGroups.groups p.base.partition.members.owner (succ v)
    let changed := advanced succ state source v time
    let view := meaning (advance width bits state.base.certificate.next state.base.nextSlot source v time
      (PaperRowWordModel.native graph.outgoing)) records cursors
    let newCells := NeighborSweep.loopCells groups p.base.nextSlot (IndexedOwners.eraseMembers cells source v)
    ∃ newOrder newShape,
      StoredRep bits view.records changed graph newOrder ∧ CertificateMachine.Model changed.base newCells newOrder newShape ∧
      Equiv (interpret newCells newShape) (History.step E v time (interpret cells shape)) ∧
      view.answer=(changed.base.certificate.next,changed.base.nextSlot) ∧
      view.words≤4194304*((succ v).length+1) ∧ view.calls≤1024*((succ v).length+1) := by
  obtain ⟨outOrder,outShape,rep,semantic,history,reply,words,calls,_⟩ :=
    advance_correct_with_scratch (width:=width) bits source v time records cursors state graph E
      cells order shape h model front closed hg hw size hs hv ht labels hn hslot
  exact ⟨outOrder,outShape,rep,semantic,history,reply,words,calls⟩

theorem advance_expected {width : Nat} (bits source v time : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (E : Nat → Nat → Bool)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (h : StoredRep bits records state graph order) (model : CertificateMachine.Model state.base cells order shape)
    (front : (IndexedFront.peek state.base.partition).1=some (source,v))
    (closed : PaperRowWordModel.Closed bits graph.outgoing) (hg : PaperGraphIndex.Model E graph)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (hs : PaperMemberWordModel.Cell bits source) (hv : v<2^bits) (ht : time<2^bits)
    (labels : ∀ u ∈ PaperFirstHitPass.neighbors graph.outgoing v, PaperMemberWordModel.Vertex bits u)
    (hn : state.base.certificate.next+2*(PaperFirstHitPass.neighbors graph.outgoing v).length+4<2^bits)
    (hslot : PaperMemberWordModel.Cell bits (state.base.nextSlot+(PaperFirstHitPass.neighbors graph.outgoing v).length+1))
    (old : PaperAffineHash.Seed width → Stores) (represented : ∀ seed, Models seed (old seed) records cursors)
    (room : Room width records (1024*((PaperFirstHitPass.neighbors graph.outgoing v).length+1))) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let program := advance width bits state.base.certificate.next state.base.nextSlot source v time
      (PaperRowWordModel.native graph.outgoing)
    let view := meaning program records cursors
    let changed := advanced succ state source v time
    (∀ seed, Models seed (run seed program (old seed)).value.2 view.records view.cursors ∧
      (run seed program (old seed)).value.1=(changed.base.certificate.next,changed.base.nextSlot)) ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed program (old seed))) ≤
      536870912*((succ v).length+1)*PaperAffineHash.samples width := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let program := advance width bits state.base.certificate.next state.base.nextSlot source v time
    (PaperRowWordModel.native graph.outgoing)
  let view := meaning program records cursors
  obtain ⟨_,_,_,_,_,reply,words,calls⟩ := advance_correct bits source v time records cursors
    state graph E cells order shape h model front closed hg hw size hs hv ht labels hn hslot
  have callBound : view.calls≤1024*((succ v).length+1) := calls
  have execution := PaperBankProgram.correct_mean (by omega : 2≤width) program old records cursors represented (by
    intro bank
    have bound : (records bank).length+1024*((succ v).length+1)<2^(width-2) := room bank
    change (records bank).length+view.calls<2^(width-2)
    omega)
  refine ⟨fun seed => ⟨(execution.1 seed).1,(execution.1 seed).2.trans reply⟩,?_⟩
  have cap : view.words+262144*(view.calls+1)≤536870912*((succ v).length+1) := by
    have wordBound : view.words≤4194304*((succ v).length+1) := words
    omega
  exact Nat.le_trans execution.2.2 (Nat.mul_le_mul_right _ cap)

end DynamicLexBFS.PaperWholeSpaceStoredStep
