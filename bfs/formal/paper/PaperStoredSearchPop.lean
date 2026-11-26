module
public import PaperStoredSearchRead

@[expose] public section

set_option maxRecDepth 2048

/-! Actual stored pop and done-index write, sequenced on their returned
banks. The old target is read before the pop, and the actual post-pop empty
reply chooses the done handle. No guessed handle or future store is passed. -/
namespace DynamicLexBFS.PaperStoredSearchPop
open PaperBankProgram PaperStoredSearchRead PaperHashBuckets PaperLinearCursor

def withBase (state : LeafMachine.State Nat) (base : CertificateMachine.State Nat) : LeafMachine.State Nat :=
  ⟨base,state.visited,state.done⟩

theorem base_post (bits : Nat) (records : Records) (state : LeafMachine.State Nat)
    (graph : PaperGraphIndex.State Nat) (hm : Post bits records state graph)
    (base : CertificateMachine.State Nat) (nr : List Entry)
    (hr : PaperMachineWord.Rep bits nr base) (hc : PaperMachineWord.Closed bits base) :
    Post bits (put records .certificate nr) (withBase state base) graph := by
  refine ⟨?_,hc,?_,hm.done_closed,hm.visited,?_,?_⟩
  · simpa only [put,ite_true,withBase] using hr
  · simpa [put,withBase] using hm.done
  · simpa [put] using hm.outgoing
  · simpa [put] using hm.incoming

theorem done_post (bits : Nat) (records : Records) (state : LeafMachine.State Nat)
    (graph : PaperGraphIndex.State Nat) (hm : Post bits records state graph)
    (done : CertificateLeafMap.Map Nat) (visited : Nat → Bool) (dr : List Entry)
    (hr : PaperPositionWordModel.Rep bits dr done) (hc : PaperFringeMean.Closed bits done)
    (hv : visited=(fun v => (done v).isSome)) :
    Post bits (put records .done dr) ⟨state.base,visited,done⟩ graph := by
  refine ⟨?_,hm.closed,?_,hc,hv,?_,?_⟩
  · simpa [put] using hm.certificate
  · simpa only [put,ite_true] using hr
  · simpa [put] using hm.outgoing
  · simpa [put] using hm.incoming

def popped (state : LeafMachine.State Nat) (source v time : Nat) : LeafMachine.State Nat :=
  let base := (PaperRecordingStep.machinePop state.base source v time).value
  ⟨base,IndexedReach.mark state.visited v,(PaperLeafStep.recordDone state.base base state.done source v).value⟩

def pop (width bits next slot source v time : Nat) : Program width (Nat × Nat) :=
  charge 128 (bind (lift .certificate (PaperCellMapWord.read width bits source)) (fun target =>
    bind (lift .certificate (PaperMachineWord.pop width bits next slot source v time)) (fun regs =>
      bind (lift .certificate (PaperMemberWordEmpty.program width bits source)) (fun empty =>
        bind (lift .done (PaperFringeMean.put width bits v (CertificateLeafMap.poppedHandle (target.getD 0) next empty)))
          (fun _ => .halt regs 64)))))

theorem pop_correct {width : Nat} (bits source v time : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (hm : Post bits records state graph)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hs : PaperMemberWordModel.Cell bits source)
    (hv : v<2^bits) (ht : time<2^bits) (hn : state.base.certificate.next+2<2^bits) :
    let view := meaning (pop width bits state.base.certificate.next state.base.nextSlot source v time) records cursors
    Post bits view.records (popped state source v time) graph ∧
    view.answer=((popped state source v time).base.certificate.next,(popped state source v time).base.nextSlot) ∧
    view.words≤8192 ∧ view.calls≤128 := by
  let p := (PaperRecordingStep.machinePop state.base source v time).value
  let a := meaning (lift .certificate (PaperCellMapWord.read width bits source)) records cursors
  have ra := PaperCellMapWord.read_meaning (width:=width) bits source (records .certificate) state.base.cellNode (cursors .certificate)
    hm.certificate.map (by omega) hsize (PaperMemberWordModel.cell_bound bits source hs)
  have aspec : a=⟨state.base.cellNode source,records,
      put cursors .certificate (PaperLinearPolicy.choose (cursors .certificate) (records .certificate).length),192,2⟩ := by
    simp only [a,meaning_lift,ra,put_same] <;> rfl
  have pa : Post bits a.records state graph := by rw [aspec];exact hm
  let b := meaning (lift .certificate (PaperMachineWord.pop width bits state.base.certificate.next state.base.nextSlot source v time)) a.records a.cursors
  let sb := PaperRequestProgram.meaning (PaperMachineWord.pop width bits state.base.certificate.next state.base.nextSlot source v time)
    (a.cursors .certificate) (a.records .certificate)
  have rb := PaperMachineWord.pop_correct (width:=width) bits source v time (a.records .certificate) state.base (a.cursors .certificate)
    pa.certificate pa.closed (by omega) hsize hs hv ht hn
  have cb := PaperMachineWord.pop_bounds (width:=width) bits source v time (a.records .certificate) state.base (a.cursors .certificate)
    pa.certificate pa.closed (by omega) hsize hs hv ht hn
  have pb : Post bits b.records (withBase state p) graph := by
    change Post bits (put a.records .certificate sb.records) (withBase state p) graph
    exact base_post bits a.records state graph pa p sb.records rb.1.represented rb.1.closed
  have banswer : b.answer=(p.certificate.next,p.nextSlot) := rb.1.answer
  have bw : b.words≤4224 := by change sb.words+128≤4224;have h : sb.words≤4096 := cb.1;omega
  have bc : b.calls≤65 := by change sb.calls+1≤65;have h : sb.calls≤64 := cb.2;omega
  let c := meaning (lift .certificate (PaperMemberWordEmpty.program width bits source)) b.records b.cursors
  have rc := PaperMemberWordEmpty.meaning_correct (width:=width) bits source (b.records .certificate) p.partition.members (b.cursors .certificate)
    pb.certificate.partition.members (by omega) (by omega) hs
  have cspec : c=⟨(PaperRecordingCells.emptyCell p.partition.members source).value,b.records,
      put b.cursors .certificate (PaperLinearPolicy.choose (b.cursors .certificate) (b.records .certificate).length),192,2⟩ := by
    simp only [c,meaning_lift,rc,put_same] <;> rfl
  have pc : Post bits c.records (withBase state p) graph := by rw [cspec];exact pb
  let target := CertificateLeafMap.poppedHandle ((state.base.cellNode source).getD 0) state.base.certificate.next
    (PaperRecordingCells.emptyCell p.partition.members source).value
  have targetBound : target<2^bits := by
    have oldTarget := PaperMachineWord.target_bound bits source state.base hm.closed (PaperMemberWordModel.cell_bound bits source hs)
    dsimp only [target,CertificateLeafMap.poppedHandle]
    split <;> omega
  let d := meaning (lift .done (PaperFringeMean.put width bits v target)) c.records c.cursors
  let sd := PaperRequestProgram.meaning (PaperFringeMean.put width bits v target) (c.cursors .done) (c.records .done)
  have rd := PaperFringeMean.put_spec (width:=width) bits v target (c.records .done) state.done (c.cursors .done) pc.done pc.done_closed (by omega) hv targetBound
  have pd : Post bits d.records (popped state source v time) graph := by
    have visited := PaperDoneVisited.mark_put state.visited state.done v target hm.visited
    have built := done_post bits c.records (withBase state p) graph pc (MemoWalk.put state.done v target)
      (IndexedReach.mark state.visited v) sd.records rd.1 rd.2.1 visited
    exact built
  have dw : d.words=192 := by change sd.words+128=192;rw [rd.2.2.2.1]
  have dc : d.calls=2 := by change sd.calls+1=2;rw [rd.2.2.2.2]
  have normal : meaning (pop width bits state.base.certificate.next state.base.nextSlot source v time) records cursors=
      ⟨b.answer,d.records,d.cursors,a.words+(b.words+(c.words+(d.words+64)))+128,
        a.calls+(b.calls+(c.calls+(d.calls+0)))⟩ := by
    simp only [pop,meaning_charge,meaning_bind,meaning]
    rw [show a.answer=state.base.cellNode source by rw [aspec],
      show c.answer=(PaperRecordingCells.emptyCell p.partition.members source).value by rw [cspec]] <;> rfl
  rw [normal]
  refine ⟨pd,banswer,?_,?_⟩
  · change a.words+(b.words+(c.words+(d.words+64)))+128≤8192
    have aw : a.words=192 := by rw [aspec]
    have cw : c.words=192 := by rw [cspec]
    omega
  · change a.calls+(b.calls+(c.calls+(d.calls+0)))≤128
    have ac : a.calls=2 := by rw [aspec]
    have cc : c.calls=2 := by rw [cspec]
    omega

end DynamicLexBFS.PaperStoredSearchPop
