module
public import PaperWholeSpaceStoredFinishModel
public import PaperWholeSpaceStoredAdvance
public import PaperWholeSpaceDoneInventory

@[expose] public section

set_option maxRecDepth 2048

/-! S02.correct and S04.expectation. The concrete bank continuation takes
its branches from the reached replies and consumes the actual returned
banks. Both successful and failed incoming-row tests are paid. -/
namespace DynamicLexBFS.PaperWholeSpaceStoredFinish
open History PaperBankProgram PaperStoredSearchRead PaperStoredSearchWork
open PaperWholeSpaceStoredStep PaperWholeSpaceDoneInventory

theorem finish_correct_with_domains {width : Nat} (bits r fuel time : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (E : Nat → Nat → Bool)
    (order seen : List Nat) (history : Tree Nat)
    (rep : StoredRep bits records state graph order) (logical : LeafMachine.Model state seen history)
    (only : OnlyDone bits (records .done)) (hg : PaperGraphIndex.Model E graph)
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : time+(source (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r fuel time state).work<2^bits)
    (hn : state.base.certificate.next+2*(source (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r fuel time state).work+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+(source (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r fuel time state).work+1)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let result := source succ pred r fuel time state
    let view := meaning (finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fuel time state.base.certificate.next state.base.nextSlot) records cursors
    ∃ finalOrder,
      StoredRep bits view.records result.state graph finalOrder ∧ OnlyDone bits (view.records .done) ∧
      view.answer=(result.suffix,result.state.base.certificate.next,result.state.base.nextSlot) ∧
      view.words≤16777216*result.work ∧ view.calls≤1152*result.work ∧
      (PaperWholeSpaceScratch.Empty bits (records .certificate) →
        PaperWholeSpaceScratch.Empty bits (view.records .certificate)) ∧
      PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (view.records .certificate) := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  change time+(source succ pred r fuel time state).work<2^bits at ht
  change state.base.certificate.next+2*(source succ pred r fuel time state).work+4<2^bits at hn
  change PaperMemberWordModel.Cell bits (state.base.nextSlot+(source succ pred r fuel time state).work+1) at hs
  have inputs := PaperGraphRead.row_inputs graph E hg
  obtain ⟨inRows,inModel,_⟩ := hg.2
  induction fuel generalizing time state records cursors order seen history with
  | zero => exact ⟨order,rep,only,rfl,by change 64≤16777216; decide,by change 0≤1152; decide,id,PaperIndexedWordFrame.keeps_refl _ _⟩
  | succ fuel ih =>
    let a := meaning (peek width bits) records cursors
    have front := peek_correct (width:=width) bits records cursors state graph rep.word (by omega) size
    have aRecords : a.records=records := front.2.1
    have repA : StoredRep bits a.records state graph order := by rw [aRecords]; exact rep
    have onlyA : OnlyDone bits (a.records .done) := by rw [aRecords]; exact only
    have aw : a.words=192 := front.2.2.1
    have ac : a.calls≤3 := front.2.2.2.1
    cases found : (IndexedFront.peek state.base.partition).1 with
    | none =>
      simp only [finish,meaning_charge,meaning_bind,front.1,found,meaning,source]
      refine ⟨order,repA,onlyA,by trivial,?_,?_,?_,?_⟩
      · change a.words+64+128≤16777216
        omega
      · change a.calls+0≤1152
        omega
      · rw [aRecords]
        exact id
      · rw [aRecords]
        exact PaperIndexedWordFrame.keeps_refl _ _
    | some pair =>
      rcases pair with ⟨cell,v⟩
      have domains := front.2.2.2.2 cell v (front.1.trans found)
      have vb := PaperMemberWordModel.vertex_bound bits v domains.2
      let b := meaning (reach width bits r v (PaperRowWordModel.native graph.incoming)) a.records a.cursors
      have reached := reach_correct (width:=width) bits r v a.records a.cursors state graph inRows repA.word
        hin inModel (by omega) vb
      have bRecords : b.records=a.records := reached.2.1
      have repB : StoredRep bits b.records state graph order := by rw [bRecords]; exact repA
      have onlyB : OnlyDone bits (b.records .done) := by rw [bRecords]; exact onlyA
      have bw : b.words≤4194304*((pred v).length+1) := reached.2.2.1
      have bc : b.calls≤2*(pred v).length+3 := reached.2.2.2
      have reachReply := reached.1
      dsimp only [a,b] at reachReply
      by_cases enabled : (IndexedReach.test pred r state.visited v).1=true
      · have enabledRaw : (IndexedReach.test (PaperFirstHitPass.neighbors graph.incoming) r state.visited v).1=true := enabled
        let next := advanced succ state cell v time
        let restWork := (source succ pred r fuel (time+1) next).work
        have splitWork : (source succ pred r (fuel+1) time state).work=weight succ pred v+restWork := by
          simp only [source,found,ite_eq_left enabled] <;> rfl
        have clock : time<2^bits := by omega
        have nodeRoom : state.base.certificate.next+2*(succ v).length+4<2^bits := by
          rw [splitWork] at hn
          dsimp only [weight] at hn
          omega
        have slotRoom : PaperMemberWordModel.Cell bits (state.base.nextSlot+(succ v).length+1) :=
          PaperMachineWordLoop.cell_mono bits _ _ (by rw [splitWork]; dsimp only [weight]; omega) hs
        obtain ⟨cells,shapeOrder,shape,cert,_,_⟩ := logical.2
        have aligned := PartitionIdentity.rep_unique state.base.partition.outer 0 shapeOrder order cert.partition.outer repB.live
        rw [aligned] at cert
        let c := meaning (advance width bits state.base.certificate.next state.base.nextSlot cell v time
          (PaperRowWordModel.native graph.outgoing)) b.records b.cursors
        obtain ⟨outOrder,_,nextRep,_,_,returned,cw,cc,advanceScratch,advanceCertificate⟩ := advance_correct_with_domains
          (width:=width) bits cell v time b.records b.cursors state graph E cells order shape repB
          cert found hout hg hw size domains.1 vb clock (labels v) nodeRoom slotRoom
        have nextLogical := advanced_model E succ state seen history cell v time logical found (inputs.1 v) (inputs.2.1 v)
        have doneNext : OnlyDone bits (c.records .done) :=
          stored_advance_only bits state.base.certificate.next state.base.nextSlot cell v time b.records b.cursors
            (PaperRowWordModel.native graph.outgoing) (by omega) vb onlyB
        have growth := advance_counters succ state cell v time
        change next.base.certificate.next≤state.base.certificate.next+2*((succ v).length+1) ∧
          next.base.nextSlot≤state.base.nextSlot+(succ v).length at growth
        have nextTime : time+1+restWork<2^bits := by rw [splitWork] at ht; dsimp only [weight] at ht; omega
        have nextNode : next.base.certificate.next+2*restWork+4<2^bits := by
          rw [splitWork] at hn
          dsimp only [weight] at hn
          omega
        have nextSlot : PaperMemberWordModel.Cell bits (next.base.nextSlot+restWork+1) :=
          PaperMachineWordLoop.cell_mono bits _ _ (by rw [splitWork]; dsimp only [weight]; omega) hs
        let tail := meaning (finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
          fuel (time+1) next.base.certificate.next next.base.nextSlot) c.records c.cursors
        obtain ⟨finalOrder,tailRep,tailOnly,tailAnswer,tailWords,tailCalls,tailScratch,tailCertificate⟩ := ih (time:=time+1)
          (records:=c.records) (cursors:=c.cursors) (state:=next) (order:=outOrder) (seen:=seen++[v])
          (history:=History.step E v time history) nextRep nextLogical doneNext nextTime nextNode nextSlot
        have regs : c.answer=(next.base.certificate.next,next.base.nextSlot) := returned
        dsimp only [a,b,c] at regs
        have assembled : meaning (finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
              (fuel+1) time state.base.certificate.next state.base.nextSlot) records cursors =
            ⟨(v::tail.answer.1,tail.answer.2),tail.records,tail.cursors,
              a.words+(b.words+(c.words+(tail.words+64)))+128,a.calls+(b.calls+(c.calls+(tail.calls+0)))⟩ := by
          simp only [finish,meaning_charge,meaning_bind,front.1,found,reachReply,ite_eq_left enabledRaw]
          rw [regs]
          simp only [meaning] <;> rfl
        dsimp only
        rw [assembled]
        refine ⟨finalOrder,?_,tailOnly,?_,?_,?_,?_,?_⟩
        · simpa only [source,found,ite_eq_left enabledRaw] using tailRep
        · simp only [source,found,ite_eq_left enabledRaw]
          rw [tailAnswer]
        · change a.words+(b.words+(c.words+(tail.words+64)))+128≤16777216*(source succ pred r (fuel+1) time state).work
          have cWords : c.words≤4194304*((succ v).length+1) := cw
          have tWords : tail.words≤16777216*restWork := tailWords
          rw [splitWork]
          dsimp only [weight]
          omega
        · change a.calls+(b.calls+(c.calls+(tail.calls+0)))≤1152*(source succ pred r (fuel+1) time state).work
          have cCalls : c.calls≤1024*((succ v).length+1) := cc
          have tCalls : tail.calls≤1152*restWork := tailCalls
          rw [splitWork]
          dsimp only [weight]
          omega
        · intro clean
          have cleanB : PaperWholeSpaceScratch.Empty bits (b.records .certificate) := by
            rw [bRecords,aRecords]
            exact clean
          exact tailScratch (advanceScratch cleanB)
        · have start : PaperWholeSpaceEntry.CertificateFrame bits (records .certificate) (b.records .certificate) := by
            rw [bRecords,aRecords]
            exact PaperIndexedWordFrame.keeps_refl _ _
          exact PaperIndexedWordFrame.keeps_trans _ (records .certificate) (b.records .certificate) _
            start (PaperIndexedWordFrame.keeps_trans _ (b.records .certificate) (c.records .certificate) _
              advanceCertificate tailCertificate)
      · have disabledRaw : ¬(IndexedReach.test (PaperFirstHitPass.neighbors graph.incoming) r state.visited v).1=true := enabled
        simp only [finish,meaning_charge,meaning_bind,front.1,found,reachReply,ite_eq_right disabledRaw,meaning,source]
        refine ⟨order,repB,onlyB,by trivial,?_,?_,?_,?_⟩
        · change a.words+(b.words+64)+128≤16777216*weight succ pred v
          dsimp only [weight]
          omega
        · change a.calls+(b.calls+0)≤1152*weight succ pred v
          dsimp only [weight]
          omega
        · rw [bRecords,aRecords]
          exact id
        · rw [bRecords,aRecords]
          exact PaperIndexedWordFrame.keeps_refl _ _

theorem finish_correct_with_scratch {width : Nat} (bits r fuel time : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (E : Nat → Nat → Bool)
    (order seen : List Nat) (history : Tree Nat)
    (rep : StoredRep bits records state graph order) (logical : LeafMachine.Model state seen history)
    (only : OnlyDone bits (records .done)) (hg : PaperGraphIndex.Model E graph)
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : time+(source (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r fuel time state).work<2^bits)
    (hn : state.base.certificate.next+2*(source (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r fuel time state).work+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+(source (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r fuel time state).work+1)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let result := source succ pred r fuel time state
    let view := meaning (finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fuel time state.base.certificate.next state.base.nextSlot) records cursors
    ∃ finalOrder,
      StoredRep bits view.records result.state graph finalOrder ∧ OnlyDone bits (view.records .done) ∧
      view.answer=(result.suffix,result.state.base.certificate.next,result.state.base.nextSlot) ∧
      view.words≤16777216*result.work ∧ view.calls≤1152*result.work ∧
      (PaperWholeSpaceScratch.Empty bits (records .certificate) →
        PaperWholeSpaceScratch.Empty bits (view.records .certificate)) := by
  obtain ⟨outOrder,outRep,outOnly,reply,words,calls,scratch,_⟩ :=
    finish_correct_with_domains (width:=width) bits r fuel time records cursors state graph E order seen
      history rep logical only hg hout hin hw size labels ht hn hs
  exact ⟨outOrder,outRep,outOnly,reply,words,calls,scratch⟩

theorem finish_correct {width : Nat} (bits r fuel time : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (E : Nat → Nat → Bool)
    (order seen : List Nat) (history : Tree Nat)
    (rep : StoredRep bits records state graph order) (logical : LeafMachine.Model state seen history)
    (only : OnlyDone bits (records .done)) (hg : PaperGraphIndex.Model E graph)
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hw : 2*bits+4≤width) (size : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : time+(source (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r fuel time state).work<2^bits)
    (hn : state.base.certificate.next+2*(source (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r fuel time state).work+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+(source (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r fuel time state).work+1)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let result := source succ pred r fuel time state
    let view := meaning (finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fuel time state.base.certificate.next state.base.nextSlot) records cursors
    ∃ finalOrder,
      StoredRep bits view.records result.state graph finalOrder ∧ OnlyDone bits (view.records .done) ∧
      view.answer=(result.suffix,result.state.base.certificate.next,result.state.base.nextSlot) ∧
      view.words≤16777216*result.work ∧ view.calls≤1152*result.work := by
  obtain ⟨outOrder,result,onlyOut,reply,words,calls,_⟩ :=
    finish_correct_with_scratch (width:=width) bits r fuel time records cursors state graph E
      order seen history rep logical only hg hout hin hw size labels ht hn hs
  exact ⟨outOrder,result,onlyOut,reply,words,calls⟩

end DynamicLexBFS.PaperWholeSpaceStoredFinish
