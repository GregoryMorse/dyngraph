module
public import PaperWholeSpaceStoredStep
public import PaperWholeSpaceInstalledPop
public import PaperWholeSpaceInstalledDomain
public import PaperWholeSpaceCoreInventory

@[expose] public section

set_option maxRecDepth 2048

namespace DynamicLexBFS.PaperWholeSpaceStoredStep
open PaperBankProgram PaperStoredSearchRead
open PaperStoredSearchPop (withBase base_post done_post)
open PaperHashBuckets PaperLinearCursor PaperWholeSpaceFieldSupport

structure StoredRep (bits : Nat) (records : Records) (state : LeafMachine.State Nat)
    (graph : PaperGraphIndex.State Nat) (order : List Nat) : Prop where
  word : Post bits records state graph
  live : IndexedLinks.Rep state.base.partition.outer 0 order
  owned : PaperWholeSpaceListRelease.Owned bits 0 (0 :: order) (records .certificate)
  legal : NoUnused bits (records .certificate)

theorem popped_members (state : LeafMachine.State Nat) (source v time : Nat) :
    (popped state source v time).base.partition.members =
      (PaperStoredSearchPop.popped state source v time).base.partition.members :=
  PaperWholeSpaceOuterCallers.released_members _ _

theorem pop_correct_with_domains {width : Nat} (bits source v time : Nat) (order : List Nat) (records : Records)
    (cursors : Cursors) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (h : StoredRep bits records state graph order)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hs : PaperMemberWordModel.Cell bits source)
    (hv : v<2^bits) (ht : time<2^bits) (hn : state.base.certificate.next+2<2^bits) :
    let view := meaning (pop width bits state.base.certificate.next state.base.nextSlot source v time) records cursors
    let next := popped state source v time
    let live := if (PaperWholeSpaceOuterCallers.dropped state.base.partition).isSome then order.tail else order
    StoredRep bits view.records next graph live ∧
      view.answer=(next.base.certificate.next,next.base.nextSlot) ∧ view.words≤8192 ∧ view.calls≤128 ∧
    PaperWholeSpaceScratch.Frame bits (records .certificate) (view.records .certificate) ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (view.records .certificate) := by
  let rawRun := PaperRecordingStep.machinePop state.base source v time
  let raw := rawRun.value
  let detached := PaperWholeSpaceOuterCallers.dropped state.base.partition
  let p := PaperWholeSpaceInstalled.released raw detached
  let live := if detached.isSome then order.tail else order
  let a := meaning (lift .certificate (PaperCellMapWord.read width bits source)) records cursors
  have hs' := PaperMemberWordModel.cell_bound bits source hs
  have ra := PaperCellMapWord.read_meaning (width:=width) bits source (records .certificate)
    state.base.cellNode (cursors .certificate) h.word.certificate.map (by omega) size hs'
  have aspec : a=⟨state.base.cellNode source,records,
      put cursors .certificate (PaperLinearPolicy.choose (cursors .certificate) (records .certificate).length),192,2⟩ := by
    simp only [a,meaning_lift,ra,put_same] <;> rfl
  have pa : Post bits a.records state graph := by rw [aspec]; exact h.word
  have ac : a.records .certificate = records .certificate := by rw [aspec]
  let installed := PaperWholeSpaceInstalled.pop width bits state.base.certificate.next state.base.nextSlot source v time
  let b := meaning (lift .certificate installed) a.records a.cursors
  let sb := PaperRequestProgram.meaning installed (a.cursors .certificate) (a.records .certificate)
  have rb := PaperWholeSpaceInstalled.pop_correct (width:=width) bits source v time order
    (a.records .certificate) state.base (a.cursors .certificate) pa.certificate pa.closed h.live
    (by rw [ac]; exact h.owned) (by rw [ac]; exact h.legal) (by omega) size hs hv ht hn
  have pb : Post bits b.records (withBase state p) graph := by
    change Post bits (put a.records .certificate sb.records) (withBase state p) graph
    exact base_post bits a.records state graph pa p sb.records rb.1.represented rb.1.closed
  have banswer : b.answer=(p.certificate.next,p.nextSlot) := rb.1.answer
  have certB : b.records .certificate = sb.records := by simp only [b,meaning_lift,put,ite_true,sb]
  let old := PaperMachineWord.pop width bits state.base.certificate.next state.base.nextSlot source v time
  let ob := PaperRequestProgram.meaning old (a.cursors .certificate) (a.records .certificate)
  have oldCost := PaperMachineWord.pop_correct (width:=width) bits source v time (a.records .certificate)
    state.base (a.cursors .certificate) pa.certificate pa.closed (by omega) size hs hv ht hn
  have limits := PaperMachineWord.pop_bounds (width:=width) bits source v time (a.records .certificate)
    state.base (a.cursors .certificate) pa.certificate pa.closed (by omega) size hs hv ht hn
  have boundB : b.words≤4352 ∧ b.calls≤67 := by
    have newWords : sb.words=rawRun.words+448*(PaperMachineWord.popRecord state.base source v time).requests+128+
        (if detached.isSome then 128 else 0) := rb.2.2.2.1
    have newCalls : sb.calls=rawRun.requests+6*(PaperMachineWord.popRecord state.base source v time).requests+
        (if detached.isSome then 2 else 0) := rb.2.2.2.2
    have oldWords : ob.words=rawRun.words+448*(PaperMachineWord.popRecord state.base source v time).requests+128 :=
      oldCost.2.1
    have oldCalls : ob.calls=rawRun.requests+6*(PaperMachineWord.popRecord state.base source v time).requests :=
      oldCost.2.2
    have w : ob.words≤4096 := limits.1
    have q : ob.calls≤64 := limits.2
    have extraW : (if detached.isSome then 128 else 0) ≤ 128 := by split <;> decide
    have extraQ : (if detached.isSome then 2 else 0) ≤ 2 := by split <;> decide
    change sb.words+128≤4352 ∧ sb.calls+1≤67
    omega
  let c := meaning (lift .certificate (PaperMemberWordEmpty.program width bits source)) b.records b.cursors
  have rc := PaperMemberWordEmpty.meaning_correct (width:=width) bits source (b.records .certificate)
    p.partition.members (b.cursors .certificate) pb.certificate.partition.members (by omega) (by omega) hs
  have pm : p.partition.members = raw.partition.members := popped_members state source v time
  let empty := (PaperRecordingCells.emptyCell raw.partition.members source).value
  have cspec : c=⟨empty,b.records,
      put b.cursors .certificate (PaperLinearPolicy.choose (b.cursors .certificate) (b.records .certificate).length),192,2⟩ := by
    rw [pm] at rc
    simp only [c,meaning_lift,rc,put_same] <;> rfl
  have pc : Post bits c.records (withBase state p) graph := by rw [cspec]; exact pb
  let target := CertificateLeafMap.poppedHandle ((state.base.cellNode source).getD 0) state.base.certificate.next empty
  have targetBound : target<2^bits := by
    have oldTarget := PaperMachineWord.target_bound bits source state.base h.word.closed hs'
    dsimp only [target,CertificateLeafMap.poppedHandle]
    split <;> omega
  let d := meaning (lift .done (PaperFringeMean.put width bits v target)) c.records c.cursors
  let sd := PaperRequestProgram.meaning (PaperFringeMean.put width bits v target) (c.cursors .done) (c.records .done)
  have rd := PaperFringeMean.put_spec (width:=width) bits v target (c.records .done) state.done (c.cursors .done)
    pc.done pc.done_closed (by omega) hv targetBound
  have pd : Post bits d.records (popped state source v time) graph := by
    have visited := PaperDoneVisited.mark_put state.visited state.done v target h.word.visited
    exact done_post bits c.records (withBase state p) graph pc (MemoWalk.put state.done v target)
      (IndexedReach.mark state.visited v) sd.records rd.1 rd.2.1 visited
  have certD : d.records .certificate = sb.records := by
    change (put c.records .done sd.records) .certificate = sb.records
    rw [put,ite_eq_right (by decide),cspec]
    exact certB
  have result : StoredRep bits d.records (popped state source v time) graph live :=
    ⟨pd,rb.2.1.live,certD.symm ▸ rb.2.1.supported,certD.symm ▸ rb.2.2.1⟩
  have dw : d.words=192 := by change sd.words+128=192;rw [rd.2.2.2.1]
  have dc : d.calls=2 := by change sd.calls+1=2;rw [rd.2.2.2.2]
  have normal : meaning (pop width bits state.base.certificate.next state.base.nextSlot source v time) records cursors=
      ⟨b.answer,d.records,d.cursors,a.words+(b.words+(c.words+(d.words+64)))+128,
        a.calls+(b.calls+(c.calls+(d.calls+0)))⟩ := by
    simp only [pop,meaning_charge,meaning_bind,meaning]
    rw [show a.answer=state.base.cellNode source by rw [aspec],show c.answer=empty by rw [cspec]] <;> rfl
  rw [normal]
  refine ⟨result,banswer,?_,?_,?_,?_⟩
  · change a.words+(b.words+(c.words+(d.words+64)))+128≤8192
    have aw : a.words=192 := by rw [aspec]
    have cw : c.words=192 := by rw [cspec]
    omega
  · change a.calls+(b.calls+(c.calls+(d.calls+0)))≤128
    have aCalls : a.calls=2 := by rw [aspec]
    have cCalls : c.calls=2 := by rw [cspec]
    omega
  · rw [certD,←ac]
    exact PaperWholeSpaceScratch.installed_pop (width:=width) bits source v time
      (a.records .certificate) state.base (a.cursors .certificate) pa.certificate pa.closed
      (by omega) size hs hv ht hn
  · rw [certD,←ac]
    exact PaperWholeSpaceEntry.installed_pop_domain (width:=width) bits source v time
      (a.records .certificate) state.base (a.cursors .certificate) pa.certificate pa.closed
      (by omega) size hs hv ht hn

theorem pop_correct_with_frame {width : Nat} (bits source v time : Nat) (order : List Nat) (records : Records)
    (cursors : Cursors) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (h : StoredRep bits records state graph order)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hs : PaperMemberWordModel.Cell bits source)
    (hv : v<2^bits) (ht : time<2^bits) (hn : state.base.certificate.next+2<2^bits) :
    let view := meaning (pop width bits state.base.certificate.next state.base.nextSlot source v time) records cursors
    let next := popped state source v time
    let live := if (PaperWholeSpaceOuterCallers.dropped state.base.partition).isSome then order.tail else order
    StoredRep bits view.records next graph live ∧
      view.answer=(next.base.certificate.next,next.base.nextSlot) ∧ view.words≤8192 ∧ view.calls≤128 ∧
    PaperWholeSpaceScratch.Frame bits (records .certificate) (view.records .certificate) := by
  obtain ⟨rep,reply,words,calls,scratch,_⟩ := pop_correct_with_domains
    (width:=width) bits source v time order records cursors state graph h hw size hs hv ht hn
  exact ⟨rep,reply,words,calls,scratch⟩

theorem pop_correct {width : Nat} (bits source v time : Nat) (order : List Nat) (records : Records)
    (cursors : Cursors) (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat)
    (h : StoredRep bits records state graph order)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (hs : PaperMemberWordModel.Cell bits source)
    (hv : v<2^bits) (ht : time<2^bits) (hn : state.base.certificate.next+2<2^bits) :
    let view := meaning (pop width bits state.base.certificate.next state.base.nextSlot source v time) records cursors
    let next := popped state source v time
    let live := if (PaperWholeSpaceOuterCallers.dropped state.base.partition).isSome then order.tail else order
    StoredRep bits view.records next graph live ∧
      view.answer=(next.base.certificate.next,next.base.nextSlot) ∧ view.words≤8192 ∧ view.calls≤128 := by
  obtain ⟨rep,reply,words,calls,_⟩ := pop_correct_with_frame
    (width:=width) bits source v time order records cursors state graph h hw size hs hv ht hn
  exact ⟨rep,reply,words,calls⟩

end DynamicLexBFS.PaperWholeSpaceStoredStep
