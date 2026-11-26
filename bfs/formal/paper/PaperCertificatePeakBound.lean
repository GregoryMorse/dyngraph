module
public import PaperCertificatePeakSource

@[expose] public section

/-! D4: derive graph-size node-heap bounds from actual certificate
ownership and recorded replay, rather than supplying a space invariant. -/
namespace DynamicLexBFS.PaperCertificatePeakBound
open History Completion CertificateHeap PaperCertificatePeakProgram PaperCertificatePeakBasic

theorem model_bound (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat) (state : OrderCore.State Nat)
    (model : OrderCore.Model E r V order state) (root : r∈V) (unique : V.Nodup) (closed : Closed E V) :
    (CertificateFootprint.allocated state.machine.base.certificate).length≤2*PaperTimeClausesModel.graphSize E V+3 := by
  obtain ⟨cells,slots,shape,hm,he,_⟩:=model.machine.2
  exact CertificateFootprint.recorded_storage_bound state.machine.base.certificate shape cells E r V order
    hm.certificate hm.footprint he root unique model.rooted.2.1
    (fun v member => reachable_in E r V closed root v ((model.rooted.2.2.1 v).mpr member))

theorem order_bound (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre post : List Nat) (state : OrderCore.State Nat) (supported : StoredExecutable.Supported state.machine.base)
    (succ pred : Nat → List Nat) (model : OrderCore.Model E r V (pre++pivot::post) state)
    (root : r∈V) (unique : V.Nodup) (target : y∈V) (keep : y∉pre++[pivot]) (changed : E pivot y= !ins)
    (outgoing : ∀ v w,w∈succ v ↔ Dynamic.update ins E pivot y v w=true) (rows : ∀ v,(succ v).Nodup)
    (incoming : ∀ v p,p∈pred v ↔ Dynamic.update ins E pivot y p v=true)
    (closed : Closed (Dynamic.update ins E pivot y) V) :
    ∀ point,point∈PaperCertificatePeakProgram.order state supported ins pivot y r succ pred →
      bounded point ∧ nodes point≤2*PaperTimeClausesModel.graphSize E V+
        2*PaperTimeClausesModel.graphSize (Dynamic.update ins E pivot y) V+8 := by
  have oldClosed : Closed E V:=by
    intro u hu v edge
    by_cases up : u=pivot
    · by_cases vy : v=y
      · simpa only [vy] using target
      · exact closed u hu v (by simpa only [Dynamic.update,up,ite_true,Dynamic.changed,ite_eq_right vy] using edge)
    · exact closed u hu v (by simpa only [Dynamic.update,ite_eq_right up] using edge)
  have before:=model_bound E r V (pre++pivot::post) state model root unique oldClosed
  change (CertificateFootprint.allocated state.machine.base.certificate).length≤2*(V.length+Size.arcs E V)+3 at before
  have after:=(OrderUpdate.update_correct_cost ins E r pivot y V pre post state supported succ pred model
    root unique target keep changed outgoing rows incoming closed).2.1
  have checked:=PaperCertificatePeakSource.update_bound state.machine.base state.machine.done
    ((state.globalOrder.position pivot).getD 0) supported
    (StoredEnumeration.build state.globalOrder state.machine pivot (state.registered+1)).input ins pivot y r
    state.globalOrder.position succ pred state.registered
  intro point member
  obtain ⟨pointBound,hitCount⟩:=checked point member
  change (CertificateFootprint.allocated (OrderUpdate.update state supported ins pivot y r succ pred).state.machine.base.certificate).length≤
    2*(V.length+Size.arcs (Dynamic.update ins E pivot y) V)+3 at after
  refine ⟨pointBound,?_⟩
  change nodes point≤2*(V.length+Size.arcs E V)+2*(V.length+Size.arcs (Dynamic.update ins E pivot y) V)+8
  change nodes point≤(CertificateFootprint.allocated state.machine.base.certificate).length+
    (CertificateFootprint.allocated (OrderUpdate.update state supported ins pivot y r succ pred).state.machine.base.certificate).length+2 at hitCount
  omega

theorem seed_below (r : Nat) (V : List Nat) :
    Below (if (BoundaryLists.erase r V).1=[] then [observe (CertificateRecord.initial 1)]
      else fork (CertificateRecord.initial 1) 1 .root 0 (.cell 2) (.cell 1))
      (observe (InitialState.start r V).base.certificate) := by
  by_cases residue : (BoundaryLists.erase r V).1=[]
  · simpa only [residue,ite_true,InitialState.start,InitialState.create,StoredUpdate.start,BoundarySeed.seed,
      CollapseView.join,InitialView.build,InitialView.singleView,CollapseView.certificate,CollapseStore.record,CertificateRecord.initial] using
      below_single (observe (CertificateRecord.initial (α:=Nat) 1)) (CertificateRecord.initial_valid 1).allocated
  · simpa only [residue,ite_false,InitialState.start,InitialState.create,StoredUpdate.start,BoundarySeed.seed,
      CollapseView.join,InitialView.build,CollapseView.certificate,CollapseStore.record] using
      (PaperCertificatePeakRecord.fork_growth (CertificateRecord.initial (α:=Nat) 1) 1 .root 0 (.cell 2) (.cell 1)
        (CertificateRecord.initial_valid 1).allocated).2

theorem initial_bound (E : Nat → Nat → Bool) (r : Nat) (V : List Nat) (graph : PaperGraphIndex.State Nat)
    (hg : PaperGraphIndex.Model E graph) (support : PaperGraphSupport.Support E V) (root : r∈V) (unique : V.Nodup) :
    ∀ point,point∈PaperCertificatePeakProgram.initial (PaperFirstHitPass.neighbors graph.outgoing)
      (PaperFirstHitPass.neighbors graph.incoming) r V →
      bounded point ∧ nodes point≤2*PaperTimeClausesModel.graphSize E V+3 := by
  let succ:=PaperFirstHitPass.neighbors graph.outgoing
  let pred:=PaperFirstHitPass.neighbors graph.incoming
  have inputs:=PaperGraphRead.row_inputs graph E hg
  obtain ⟨source,peek⟩:=InitialSearch.start_peek r V root unique
  have front : (IndexedFront.peek (InitialState.start r V).base.partition).1=some (source,r):=by rw [peek]
  obtain ⟨cells,slots,shape,model,_,_,_⟩:=(InitialState.create_correct_cost r V root unique).1
  have first:=PaperCertificatePeakGrow.advance succ (InitialState.start r V) source r 1 model.certificate.allocated
  have tail:=PaperCertificatePeakGrow.finish succ pred r V.length 2 (LeafMachine.advance succ (InitialState.start r V) source r 1).1 first.1.bounded
  have seed:=below_extend _ _ _ (seed_below r V) (growth_trans _ _ _ first.1 tail.1)
  have begin:=below_extend _ _ _ first.2 tail.1
  have all:=below_append _ _ _ seed (below_append _ _ _ begin tail.2)
  obtain ⟨_,_,_,_,_,_,count⟩:=(InitialSearch.search_correct_cost E succ pred r V inputs.1 inputs.2.1 inputs.2.2
    (PaperGraphSupport.support_closed E V support) root unique).2.2.2.1
  have same : (InitialSearch.search succ pred r V).state=
      (LeafCompletion.finish succ pred r V.length 2 (LeafMachine.advance succ (InitialState.start r V) source r 1).1).state:=by
    have peek' : IndexedFront.peek (StoredUpdate.start (InitialState.create r V) (fun _ => none) 0).base.partition=(some (source,r),4):=peek
    simp only [InitialSearch.search,peek',InitialState.start]
  rw [same] at count
  intro point member
  simp only [PaperCertificatePeakProgram.initial,front,List.mem_cons] at member
  rcases member with h | h
  · subst point
    exact ⟨fun _ _ => rfl,by change 0≤_;omega⟩
  · have checked:=PaperCertificatePeakSource.below_count _ _ all point h
    change nodes (observe (LeafCompletion.finish succ pred r V.length 2
      (LeafMachine.advance succ (InitialState.start r V) source r 1).1).state.base.certificate)≤
        2*PaperTimeClausesModel.graphSize E V+3 at count
    exact ⟨checked.1,Nat.le_trans checked.2 count⟩

end DynamicLexBFS.PaperCertificatePeakBound
