module
public import PaperStoredSearchAdvance

@[expose] public section

set_option maxRecDepth 2048

/-! Complete reply-driven stored search. It consumes returned front/reach
answers, pop/refinement registers and banks. The actual emitted list and
certificate state are proved equal to the existing correct source search. -/
namespace DynamicLexBFS.PaperStoredSearchWord
open PaperBankProgram PaperStoredSearchRead PaperStoredSearchAdvance PaperStoredSearchWork

def finish (width bits r : Nat) (outgoing incoming : PaperRowWordModel.Native) :
    Nat → Nat → Nat → Nat → Program width (List Nat × (Nat × Nat))
  | 0,_,next,slot => .halt ([],next,slot) 64
  | fuel+1,time,next,slot => charge 128 (bind (peek width bits) (fun found =>
      match found with
      | none => .halt ([],next,slot) 64
      | some (source,v) => bind (reach width bits r v incoming) (fun reached =>
          if reached then bind (advance width bits next slot source v time outgoing) (fun regs =>
            bind (finish width bits r outgoing incoming fuel (time+1) regs.1 regs.2)
              (fun tail => .halt (v::tail.1,tail.2) 64))
          else .halt ([],next,slot) 64)))

theorem finish_correct {width : Nat} (bits r fuel time : Nat) (records : Records) (cursors : Cursors)
    (state : LeafMachine.State Nat) (graph : PaperGraphIndex.State Nat) (outRows inRows : Nat → List Nat)
    (hm : Post bits records state graph)
    (hout : PaperRowWordModel.Closed bits graph.outgoing) (hin : PaperRowWordModel.Closed bits graph.incoming)
    (hgo : CircularIndex.Model graph.outgoing outRows) (hgi : CircularIndex.Model graph.incoming inRows)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits)
    (labels : ∀ p u,u∈PaperFirstHitPass.neighbors graph.outgoing p → PaperMemberWordModel.Vertex bits u)
    (ht : time+work (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) r fuel time state<2^bits)
    (hn : state.base.certificate.next+2*work (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) r fuel time state+4<2^bits)
    (hs : PaperMemberWordModel.Cell bits (state.base.nextSlot+
      work (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) r fuel time state+1)) :
    let succ := PaperFirstHitPass.neighbors graph.outgoing
    let pred := PaperFirstHitPass.neighbors graph.incoming
    let source := LeafCompletion.finish succ pred r fuel time state
    let view := meaning (finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
      fuel time state.base.certificate.next state.base.nextSlot) records cursors
    Post bits view.records source.state graph ∧
    view.answer=(source.suffix,source.state.base.certificate.next,source.state.base.nextSlot) ∧
    view.words≤16777216*work succ pred r fuel time state ∧ view.calls≤8192*work succ pred r fuel time state := by
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  change time+work succ pred r fuel time state<2^bits at ht
  change state.base.certificate.next+2*work succ pred r fuel time state+4<2^bits at hn
  change PaperMemberWordModel.Cell bits (state.base.nextSlot+work succ pred r fuel time state+1) at hs
  induction fuel generalizing time state records cursors with
  | zero => exact ⟨hm,rfl,by change 64≤16777216;decide,by change 0≤8192;decide⟩
  | succ fuel ih =>
    let a := meaning (peek width bits) records cursors
    have front := peek_correct (width:=width) bits records cursors state graph hm (by omega) hsize
    have pa : Post bits a.records state graph := by rw [front.2.1];exact hm
    cases found : (IndexedFront.peek state.base.partition).1 with
    | none =>
      simp only [finish,meaning_charge,meaning_bind,front.1,found,meaning,LeafCompletion.finish,work]
      refine ⟨pa,by trivial,?_,?_⟩
      · have h : a.words=192 := front.2.2.1
        change a.words+64+128≤16777216;omega
      · have h : a.calls≤3 := front.2.2.2.1
        change a.calls+0≤8192;omega
    | some pair =>
      rcases pair with ⟨source,v⟩
      have domains := front.2.2.2.2 source v (front.1.trans found)
      have vb := PaperMemberWordModel.vertex_bound bits v domains.2
      let b := meaning (reach width bits r v (PaperRowWordModel.native graph.incoming)) a.records a.cursors
      have reached := reach_correct (width:=width) bits r v a.records a.cursors state graph inRows pa hin hgi (by omega) vb
      have pb : Post bits b.records state graph := by rw [reached.2.1];exact pa
      have reachedReply := reached.1
      dsimp only [a,b] at reachedReply
      by_cases enabled : (IndexedReach.test pred r state.visited v).1=true
      · have enabledRaw : (IndexedReach.test (PaperFirstHitPass.neighbors graph.incoming) r state.visited v).1=true := enabled
        let next := (LeafMachine.advance succ state source v time).1
        let restWork := work succ pred r fuel (time+1) next
        have splitWork : work succ pred r (fuel+1) time state=weight succ pred v+restWork := by
          simp only [work,found,ite_eq_left enabled] <;> rfl
        have clock : time<2^bits := by omega
        have nodeRoom : state.base.certificate.next+2*(succ v).length+4<2^bits := by
          rw [splitWork] at hn;dsimp only [weight] at hn;omega
        have slotRoom : PaperMemberWordModel.Cell bits (state.base.nextSlot+(succ v).length+1) :=
          PaperMachineWordLoop.cell_mono bits _ _ (by rw [splitWork];dsimp only [weight];omega) hs
        let c := meaning (advance width bits state.base.certificate.next state.base.nextSlot source v time
          (PaperRowWordModel.native graph.outgoing)) b.records b.cursors
        have advanced := advance_correct (width:=width) bits source v time b.records b.cursors state graph outRows pb hout hgo hw hsize
          domains.1 vb clock labels nodeRoom slotRoom
        have growth := counters succ state source v time
        change next.base.certificate.next≤state.base.certificate.next+2*((succ v).length+1) ∧
          next.base.nextSlot≤state.base.nextSlot+(succ v).length at growth
        have nextTime : time+1+restWork<2^bits := by rw [splitWork] at ht;dsimp only [weight] at ht;omega
        have nextNode : next.base.certificate.next+2*restWork+4<2^bits := by
          rw [splitWork] at hn;dsimp only [weight] at hn;omega
        have nextSlot : PaperMemberWordModel.Cell bits (next.base.nextSlot+restWork+1) :=
          PaperMachineWordLoop.cell_mono bits _ _ (by rw [splitWork];dsimp only [weight];omega) hs
        let tail := meaning (finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
          fuel (time+1) next.base.certificate.next next.base.nextSlot) c.records c.cursors
        have continued := ih (time:=time+1) (records:=c.records) (cursors:=c.cursors) (state:=next)
          advanced.1 nextTime nextNode nextSlot
        have advancedReply := advanced.2.1
        dsimp only [a,b,c] at advancedReply
        have normal : meaning (finish width bits r (PaperRowWordModel.native graph.outgoing) (PaperRowWordModel.native graph.incoming)
              (fuel+1) time state.base.certificate.next state.base.nextSlot) records cursors=
            ⟨(v::tail.answer.1,tail.answer.2),tail.records,tail.cursors,
              a.words+(b.words+(c.words+(tail.words+64)))+128,a.calls+(b.calls+(c.calls+(tail.calls+0)))⟩ := by
          simp only [finish,meaning_charge,meaning_bind,front.1,found,reachedReply,ite_eq_left enabledRaw]
          rw [advancedReply]
          simp only [meaning] <;> rfl
        rw [normal]
        refine ⟨?_,?_,?_,?_⟩
        · simpa only [LeafCompletion.finish,found,ite_eq_left enabledRaw] using continued.1
        · simp only [LeafCompletion.finish,found,ite_eq_left enabledRaw]
          rw [continued.2.1]
        · change a.words+(b.words+(c.words+(tail.words+64)))+128≤16777216*work succ pred r (fuel+1) time state
          have aw : a.words=192 := front.2.2.1
          have bw : b.words≤4194304*((pred v).length+1) := reached.2.2.1
          have cw : c.words≤4194304*((succ v).length+1) := advanced.2.2.1
          have tw : tail.words≤16777216*restWork := continued.2.2.1
          rw [splitWork];dsimp only [weight];omega
        · change a.calls+(b.calls+(c.calls+(tail.calls+0)))≤8192*work succ pred r (fuel+1) time state
          have ac : a.calls≤3 := front.2.2.2.1
          have bc : b.calls≤2*(pred v).length+3 := reached.2.2.2
          have cc : c.calls≤1024*((succ v).length+1) := advanced.2.2.2
          have tc : tail.calls≤8192*restWork := continued.2.2.2
          rw [splitWork];dsimp only [weight];omega
      · have disabledRaw : ¬(IndexedReach.test (PaperFirstHitPass.neighbors graph.incoming) r state.visited v).1=true := enabled
        simp only [finish,meaning_charge,meaning_bind,front.1,found,reachedReply,ite_eq_right disabledRaw,meaning,
          LeafCompletion.finish,work]
        refine ⟨pb,by trivial,?_,?_⟩
        · have aw : a.words=192 := front.2.2.1
          have bw : b.words≤4194304*((pred v).length+1) := reached.2.2.1
          change a.words+(b.words+64)+128≤16777216*weight succ pred v
          dsimp only [weight];omega
        · have ac : a.calls≤3 := front.2.2.2.1
          have bc : b.calls≤2*(pred v).length+3 := reached.2.2.2
          change a.calls+(b.calls+0)≤8192*weight succ pred v
          dsimp only [weight];omega

end DynamicLexBFS.PaperStoredSearchWord
