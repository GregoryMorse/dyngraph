module
public import PaperWholeSpaceStoredModel
public import PaperWholeSpaceSweepOrder

@[expose] public section

/-! S02.correct. Transfer the checked source search model to the successor
of the release-aware advance. The two successors share their ordered cells
and certificate shape. Their visited state and done map are identical. -/
namespace DynamicLexBFS.PaperWholeSpaceStoredStep
open History CertificateHeap CertificateContext

theorem popped_pair (state : LeafMachine.State Nat) (source v time : Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model state.base cells order shape)
    (front : (IndexedFront.peek state.base.partition).1=some (source,v)) :
    ∃ newOrder newShape,
      CertificateMachine.Model (popped state source v time).base
        (IndexedOwners.eraseMembers cells source v) newOrder newShape ∧
      CertificateMachine.Model (PaperStoredSearchPop.popped state source v time).base
        (IndexedOwners.eraseMembers cells source v) newOrder newShape := by
  obtain ⟨rest,vs,orderEq,cellEq⟩ := IndexedFront.peek_some state.base.partition cells order source v model.partition front
  subst order
  obtain ⟨target,ctx,_,_,correct,_,_⟩ := CertificateMachinePop.pop_correct_cost state.base cells source rest shape v vs time model cellEq
  let raw := (PaperStoredSearchPop.popped state source v time).base
  let newOrder := IndexedFront.afterOrder source rest vs
  let newShape := plug ctx (CertificatePop.popShape target source state.base.certificate.next v time vs.isEmpty)
  have original : CertificateMachine.Model raw (IndexedOwners.eraseMembers cells source v) newOrder newShape := by
    rw [show raw=(CertificateMachinePop.pop state.base source v time).1 from
      (PaperRecordingStep.machinePop_refines state.base source v time).1]
    exact correct
  have detach := PaperWholeSpaceOuterCallers.front_dropped state.base.partition cells source v rest vs model.partition cellEq
  have outer : IndexedLinks.Rep (popped state source v time).base.partition.outer 0 newOrder := by
    change IndexedLinks.Rep
      (PaperWholeSpaceInstalled.released raw (PaperWholeSpaceOuterCallers.dropped state.base.partition)).partition.outer 0 newOrder
    rw [detach]
    by_cases empty : vs=[]
    · rw [ite_eq_left empty]
      have sorted := List.nodup_cons.mp model.partition.outer.1
      have nonzero : source≠0 := fun he => sorted.1 (he ▸ List.mem_cons_self)
      have outside : source∉0::newOrder := by
        simp [newOrder,IndexedFront.afterOrder,empty,nonzero,(List.nodup_cons.mp sorted.2).1]
      exact PaperWholeSpaceListRelease.clear_live raw.partition.outer (some 0) 0 source newOrder original.partition.outer outside
    · rw [ite_eq_right empty]
      exact original.partition.outer
  exact ⟨newOrder,newShape,PaperWholeSpaceCoreInventory.released_model raw _ _ newOrder newShape original outer,original⟩

theorem advanced_model (E : Nat → Nat → Bool) (succ : Nat → List Nat) (state : LeafMachine.State Nat)
    (seen : List Nat) (history : Tree Nat) (source v time : Nat)
    (logical : LeafMachine.Model state seen history) (front : (IndexedFront.peek state.base.partition).1=some (source,v))
    (neighbors : ∀ w, w ∈ succ v ↔ E v w=true) (distinct : (succ v).Nodup) :
    LeafMachine.Model (advanced succ state source v time) (seen++[v]) (History.step E v time history) := by
  obtain ⟨cells,order,shape,before,_,_⟩ := logical.2
  obtain ⟨popOrder,popShape,leftPre,rightPre⟩ := popped_pair state source v time cells order shape before front
  let left := popped state source v time
  let right := PaperStoredSearchPop.popped state source v time
  let groups := NeighborGroups.groups left.base.partition.members.owner (succ v)
  let removed := IndexedOwners.eraseMembers cells source v
  let newCells := NeighborSweep.loopCells groups left.base.nextSlot removed
  have same := popped_fields state source v time
  have selected := CertificateSweep.computed_matches left.base removed popOrder popShape (succ v) (E v)
    leftPre neighbors distinct
  obtain ⟨newOrder,newShape,newModel,oldModel⟩ := PaperWholeSpaceSweep.shared_loop_order groups v time (E v)
    left.base right.base removed popOrder popShape leftPre rightPre same selected
    (NeighborGroups.touched_keys_unique left.base.partition.members.owner (succ v))
  let older := (LeafMachine.advance succ state source v time).1
  let newer := advanced succ state source v time
  have groupEq : groups=NeighborGroups.groups right.base.partition.members.owner (succ v) := by
    change NeighborGroups.groups (popped state source v time).base.partition.members.owner (succ v) =
      NeighborGroups.groups (PaperStoredSearchPop.popped state source v time).base.partition.members.owner (succ v)
    rw [same.members]
  have legacyBase : older.base=(PaperRecordingStep.loop groups v time right.base).value := by
    change (LeafMachine.advance succ state source v time).1.base = _
    rw [PaperStoredSearchAdvance.source_advance]
    change (PaperRecordingStep.refine right.base (succ v) v time).value = _
    rw [groupEq,PaperGroupingSource.refine_value,
      (PaperRecordingGroups.group_refines (PaperRecordingGroups.collect right.base.partition.members.owner (succ v)).value).1,
      (PaperRecordingGroups.collect_refines right.base.partition.members.owner (succ v)).1] <;> rfl
  have oldCert : CertificateMachine.Model older.base newCells newOrder newShape := by
    rw [legacyBase]
    exact oldModel
  have actual : CertificateMachine.Model newer.base newCells newOrder newShape := newModel
  have legacy := (LeafMachine.advance_correct_cost E succ state seen history source v time logical front neighbors distinct).1
  have sameAfter := advanced_fields succ state source v time
  obtain ⟨priorCells,priorOrder,valid,cellOrder,seenRep,_,_⟩ := legacy.1
  have eqOrder := PartitionIdentity.valid_unique older.base.partition priorCells newCells priorOrder newOrder valid oldCert.partition
  rw [eqOrder.1,eqOrder.2] at cellOrder
  have visited : IndexedReach.Seen newer.visited (seen++[v]) := sameAfter.2.1.symm ▸ seenRep
  refine ⟨⟨newCells,newOrder,actual.partition,cellOrder,visited,actual.positive,
    fun c h => actual.slotBound c (actual.active c h)⟩,?_⟩
  obtain ⟨otherCells,otherOrder,otherShape,otherModel,tree,done⟩ := legacy.2
  have sameCells := PartitionIdentity.cells_unique older.base.partition.members otherCells newCells
    otherModel.partition.members oldCert.partition.members
  have sameShape := CertificateIdentity.model_shape_unique older.base otherCells newCells otherOrder newOrder
    otherShape newShape otherModel oldCert
  exact ⟨newCells,newOrder,newShape,actual,
    by simpa only [sameCells,sameShape] using tree,
    by rw [sameAfter.2.2,←sameShape]; exact done⟩

end DynamicLexBFS.PaperWholeSpaceStoredStep
