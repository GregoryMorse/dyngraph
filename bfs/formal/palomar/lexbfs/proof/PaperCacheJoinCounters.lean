module
public import PaperCacheJoinSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! Actual continuation/correction counters supply the final cache-entry
numeric margins. These are necessary D2/D4 dependencies of the stated time
and standard-model domain claims, not assumed future capacity or work. -/
namespace DynamicLexBFS.PaperCacheJoinCounters
open History Completion CertificateHeap IndexedCost

theorem finish_growth (succ pred : Nat → List Nat) (r fuel time : Nat) (state : LeafMachine.State Nat) :
    let out := LeafCompletion.finish succ pred r fuel time state
    out.state.base.certificate.next≤state.base.certificate.next+2*(out.suffix.length+mass (fun v => (succ v).length) out.suffix) ∧
    out.state.base.nextSlot≤state.base.nextSlot+mass (fun v => (succ v).length) out.suffix := by
  induction fuel generalizing time state with
  | zero =>
    exact ⟨by change state.base.certificate.next≤state.base.certificate.next;exact Nat.le_refl _,
      by change state.base.nextSlot≤state.base.nextSlot;exact Nat.le_refl _⟩
  | succ fuel ih =>
    cases front : (IndexedFront.peek state.base.partition).1 with
    | none =>
      constructor <;> simp only [LeafCompletion.finish,front,List.length_nil,mass] <;> omega
    | some pair =>
      rcases pair with ⟨source,v⟩
      by_cases reached : (IndexedReach.test pred r state.visited v).1=true
      · have advanced := PaperStoredSearchAdvance.counters succ state source v time
        have tail := ih (time+1) (LeafMachine.advance succ state source v time).1
        constructor <;> simp only [LeafCompletion.finish,front,ite_eq_left reached,List.length_cons,mass] <;> omega
      · constructor <;> simp only [LeafCompletion.finish,front,ite_eq_right reached,List.length_nil,mass] <;> omega

attribute [local irreducible] PaperActiveCore.rank StoredEnumeration.build

theorem actual_growth (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V pre post : List Nat)
    (state : CircularCore.State Nat) (graph : PaperGraphIndex.State Nat)
    (hm : CircularCore.Model E r V (pre++x::post) state) (hg : PaperGraphIndex.Model E graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (hkeep : y∉pre++[x]) (ha : E x y = !ins)
    (closed : Closed (Dynamic.update ins E x y) V) :
    let hs := CircularCore.supported E r V (pre++x::post) state hm
    let source := PaperActiveJoinSource.search state hs ins r x y graph
    let B := PaperActiveJoinSource.budget ins graph x y V pre
    source.state.base.certificate.next≤state.base.core.machine.base.certificate.next+2*B+2 ∧
    source.state.base.nextSlot≤state.base.core.machine.base.nextSlot+2*B+2 := by
  let hs := CircularCore.supported E r V (pre++x::post) state hm
  let ctx := PaperActiveSuffixEntry.context state hs ins r x y graph
  let B := PaperActiveJoinSource.budget ins graph x y V pre
  let kept := pre++[x]
  let T := pre.length+1
  let input := PaperActiveJoinSource.input state x
  let succ := PaperFirstHitPass.neighbors ctx.graph.outgoing
  let pred := PaperFirstHitPass.neighbors ctx.graph.incoming
  have old : OrderCore.Model E r V (pre++x::post) state.base.core := hm.core.core.core
  obtain ⟨cells,order,shape,model,replay,done⟩ := old.machine.2
  have inputs := PaperActiveJoinSource.parameters ins E r x y V pre post state graph hm hg hr hn hy hkeep
    cells order shape model replay
  have inputEq : input=post++(fringe (interpret cells shape)).flatten := inputs.1
  have inputSize : input.length=(remaining V kept).length := inputs.2.1
  have cutoff : (state.base.core.globalOrder.position x).getD 0=T := by
    rw [GlobalOrder.pivot_position _ pre post x old.globalOrder];rfl
  have valid : Execution.Valid E r [] 1 (kept++post) (Size.initial r V) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using old.rooted.2.2.2
  have replay' : Equiv (interpret cells shape) (History.run E 1 (kept++post) (Size.initial r V)) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using replay
  obtain ⟨cutCells,cutShape,cutResult⟩ := CutPending.prepare_correct_cost E r V kept post input
    state.base.core.machine.base state.base.core.machine.done cells order shape model done hr hn valid replay' inputEq
  have prepareEq : CutPending.prepare state.base.core.machine.base state.base.core.machine.done shape T
      model.certificate model.footprint input=
      StoredExecutable.prepare state.base.core.machine.base state.base.core.machine.done T hs input := by rfl
  have keptLength : kept.length=T := by simp only [kept,T,List.length_append,List.length_singleton]
  rw [keptLength,prepareEq] at cutResult
  have corrected := PaperStoredResumeSource.correct_counters state.base.core.machine.base state.base.core.machine.done T hs input
    ins x y (interpret cells shape) cutCells cutShape cutResult
  let repair := StoredExecutable.correct state.base.core.machine.base state.base.core.machine.done T hs input ins x y
  let start := StoredUpdate.start repair state.base.core.globalOrder.position T
  let continued := LeafCompletion.finish succ pred r state.base.core.registered (T+1) start
  have execution : ((PaperActiveJoinSource.search state hs ins r x y graph).suffix,
      (PaperActiveJoinSource.search state hs ins r x y graph).state)=(continued.suffix,continued.state) := by
    dsimp only [PaperActiveJoinSource.search,PaperActiveSuffixEntry.context,StoredExecutable.update]
    rw [cutoff] <;> rfl
  have suffixProjection := congrArg (fun p : List Nat × LeafMachine.State Nat => p.1) execution
  have stateProjection := congrArg (fun p : List Nat × LeafMachine.State Nat => p.2) execution
  have suffixEq : continued.suffix=ctx.suffix := suffixProjection.symm.trans
    (PaperActiveJoinSource.suffix state hs ins r x y graph).symm
  have growth := finish_growth succ pred r state.base.core.registered (T+1) start
  dsimp only at growth
  rw [suffixEq] at growth
  obtain ⟨distance,reference,established,position,clearFits,writeFits,oldCount,newCount,oldLength,newLength⟩ :=
    PaperDeferredOrderEntry.derive ins E r x y V pre post state graph hm hg hr hn hy hkeep ha closed
  have volume : mass (fun v => (succ v).length) ctx.suffix+ctx.suffix.length≤
      (remaining V kept).length+mass (fun v => (succ v).length) (remaining V kept) := established.volume_bound
  have paid : mass (fun v => (succ v).length) ctx.suffix+ctx.suffix.length+1≤B := by
    dsimp only [B,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope,kept]
    change _≤(remaining V (pre++[x])).length+
      mass (fun v => (PaperFirstHitPass.neighbors (PaperGraphIndex.edit ins graph x y).value.outgoing v).length) (remaining V (pre++[x]))+
      mass (fun v => (PaperFirstHitPass.neighbors (PaperGraphIndex.edit ins graph x y).value.incoming v).length) (remaining V (pre++[x]))+1
    have same : succ=PaperFirstHitPass.neighbors (PaperGraphIndex.edit ins graph x y).value.outgoing := rfl
    rw [same]
    rw [same] at volume
    dsimp only [kept] at volume
    omega
  have size : (remaining V kept).length+1≤B := by
    dsimp only [B,PaperActiveJoinSource.budget,PaperStoredSearchMean.envelope,kept];omega
  have beforeNode : start.base.certificate.next≤state.base.core.machine.base.certificate.next+2 := corrected.1
  have beforeSlot : start.base.nextSlot≤state.base.core.machine.base.nextSlot+input.length+2 := corrected.2
  have afterNode : continued.state.base.certificate.next≤start.base.certificate.next+
      2*(ctx.suffix.length+mass (fun v => (succ v).length) ctx.suffix) := growth.1
  have afterSlot : continued.state.base.nextSlot≤start.base.nextSlot+mass (fun v => (succ v).length) ctx.suffix := growth.2
  have nodeProjection := congrArg (fun s : LeafMachine.State Nat => s.base.certificate.next) stateProjection
  have slotProjection := congrArg (fun s : LeafMachine.State Nat => s.base.nextSlot) stateProjection
  constructor
  · rw [nodeProjection];change continued.state.base.certificate.next≤state.base.core.machine.base.certificate.next+2*B+2;omega
  · rw [slotProjection];change continued.state.base.nextSlot≤state.base.core.machine.base.nextSlot+2*B+2;omega

end DynamicLexBFS.PaperCacheJoinCounters
