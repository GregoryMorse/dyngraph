module
public import PaperWholeSpaceSweepCorrespondence
public import PaperWholeSpaceSweepStep

@[expose] public section

/-! S02.correct. Releasing an unlinked slot preserves the ordered ring.
The released and older split loops then share the same live order and cell
contents, even though their off-list outer fields can differ. -/
namespace DynamicLexBFS.PaperWholeSpaceSweep
open History CertificateHeap CertificateContext

theorem released_step_model (state : CertificateMachine.State Nat) (cells : Nat → List Nat)
    (pre post : List Nat) (source : Nat) (shape : Shape Nat) (hits : List Nat) (pivot time : Nat)
    (A : Nat → Bool) (model : CertificateMachine.Model state cells (pre++source::post) shape)
    (unique : hits.Nodup) (nonempty : hits≠[])
    (hitsExact : ∀ v, v ∈ hits ↔ v ∈ cells source ∧ A v=true) :
    ∃ newShape,
      CertificateMachine.Model (step state source hits pivot time)
        (IndexedCells.batchMembers cells source state.nextSlot hits)
        (IndexedRefinement.orderSpec pre post source state.nextSlot (IndexedSplit.removeHits (cells source) hits))
        newShape := by
  obtain ⟨target,ctx,_,_,checked,_,_⟩ := CertificateMachine.split_correct_cost state cells pre post source shape hits
    pivot time A model unique nonempty hitsExact
  let raw := (PaperRecordingStep.machineSplit state source hits pivot time).value
  let miss := IndexedSplit.removeHits (cells source) hits
  let newOrder := IndexedRefinement.orderSpec pre post source state.nextSlot miss
  let newShape := plug ctx (CertificateRecord.forkShape target state.certificate.next (.hit pivot) time
    (.cell state.nextSlot) (.cell source))
  have rawModel : CertificateMachine.Model raw (IndexedCells.batchMembers cells source state.nextSlot hits)
      newOrder newShape := by
    rw [show raw=(CertificateMachine.split state source hits pivot time).1 from
      (PaperRecordingStep.machineSplit_refines state source hits pivot time).1]
    exact checked
  have sourceLive : source ∈ pre++source::post := List.mem_append_right _ List.mem_cons_self
  have flag := drop_guard state cells (pre++source::post) shape source hits model sourceLive
    unique (fun v h => ((hitsExact v).mp h).1)
  change PaperWholeSpaceOuterCallers.splitDrops state.partition source state.nextSlot hits=decide (miss=[]) at flag
  have outer : IndexedLinks.Rep (step state source hits pivot time).partition.outer 0 newOrder := by
    change IndexedLinks.Rep (PaperWholeSpaceInstalled.released raw
      (if PaperWholeSpaceOuterCallers.splitDrops state.partition source state.nextSlot hits
        then some source else none)).partition.outer 0 newOrder
    rw [flag]
    by_cases emptyMiss : miss=[]
    · rw [decide_eq_true emptyMiss]
      have hsort := List.nodup_cons.mp model.partition.outer.1
      have hsides := List.nodup_append.mp hsort.2
      have nonzero : source≠0 := fun he => hsort.1 (he ▸ sourceLive)
      have absentPre : source∉pre := fun h => hsides.2.2 source h source List.mem_cons_self rfl
      have absentPost : source∉post := (List.nodup_cons.mp hsides.2.1).1
      have different : state.nextSlot≠source := fun he =>
        fresh_not_live state cells _ shape model (he.symm ▸ List.mem_cons_of_mem 0 sourceLive)
      have absent : source ∉ 0::newOrder := by
        simp [newOrder,IndexedRefinement.orderSpec,emptyMiss,nonzero,Ne.symm different,absentPre,absentPost]
      exact PaperWholeSpaceListRelease.clear_live raw.partition.outer (some 0) 0 source newOrder
        rawModel.partition.outer absent
    · rw [decide_eq_false emptyMiss]
      exact rawModel.partition.outer
  exact ⟨newShape,PaperWholeSpaceCoreInventory.released_model raw _ _ newOrder newShape rawModel outer⟩

theorem shared_loop_order (groups : List (Nat × List Nat)) (pivot time : Nat) (A : Nat → Bool)
    (left right : CertificateMachine.State Nat) (cells : Nat → List Nat) (order : List Nat)
    (shape : Shape Nat) (leftModel : CertificateMachine.Model left cells order shape)
    (rightModel : CertificateMachine.Model right cells order shape) (same : SameFields left right)
    (matching : CertificateSweep.Matches cells groups A) (keys : (groups.map Prod.fst).Nodup) :
    let newCells := NeighborSweep.loopCells groups left.nextSlot cells
    ∃ newOrder newShape,
      CertificateMachine.Model (result groups pivot time left) newCells newOrder newShape ∧
      CertificateMachine.Model (PaperRecordingStep.loop groups pivot time right).value newCells newOrder newShape := by
  induction groups generalizing left right cells order shape with
  | nil => exact ⟨order,shape,leftModel,rightModel⟩
  | cons g groups ih =>
    rcases g with ⟨source,hits⟩
    have hit := matching (source,hits) List.mem_cons_self
    have live := NeighborSweep.contract_head_live left.partition cells order ((source,hits)::groups)
      (source,hits) leftModel.partition (CertificateSweep.as_contract cells _ A matching) List.mem_cons_self
    obtain ⟨pre,post,orderEq⟩ := IndexedSplit.member_split source order live
    subst order
    let leftNext := step left source hits pivot time
    let rightNext := (PaperRecordingStep.machineSplit right source hits pivot time).value
    let newCells := IndexedCells.batchMembers cells source left.nextSlot hits
    let newOrder := IndexedRefinement.orderSpec pre post source left.nextSlot (IndexedSplit.removeHits (cells source) hits)
    obtain ⟨leftShape,modelL⟩ := released_step_model left cells pre post source shape hits pivot time A leftModel
      hit.1 hit.2.1 hit.2.2
    obtain ⟨target,ctx,_,_,rawRight,_,_⟩ := CertificateMachine.split_correct_cost right cells pre post source shape
      hits pivot time A rightModel hit.1 hit.2.1 hit.2.2
    let rightShape := plug ctx (CertificateRecord.forkShape target right.certificate.next (.hit pivot) time
      (.cell right.nextSlot) (.cell source))
    have modelR : CertificateMachine.Model rightNext newCells newOrder rightShape := by
      rw [show rightNext=(CertificateMachine.split right source hits pivot time).1 from
        (PaperRecordingStep.machineSplit_refines right source hits pivot time).1]
      simpa only [newCells,newOrder,same.slot] using rawRight
    have linked := step_fields left right source hits pivot time same
    have heap : leftNext.certificate=rightNext.certificate := linked.certificate
    have rightValid : CertificateRecord.Valid leftNext.certificate rightShape := by
      rw [heap]
      exact modelR.certificate
    have sameShape := CertificateIdentity.valid_exact_unique leftNext.certificate leftShape rightShape
      modelL.certificate rightValid modelL.footprint
    have tails := CertificateSweep.tail_matches left cells (pre++source::post) shape source hits groups A leftModel matching keys
    have continued := ih leftNext rightNext newCells newOrder leftShape modelL (sameShape.symm ▸ modelR)
      linked tails (List.nodup_cons.mp keys).2
    have slot : leftNext.nextSlot=left.nextSlot+1 := (step_counters left source hits pivot time).2
    simp only [result,PaperRecordingStep.loop,NeighborSweep.loopCells]
    simpa only [slot,newCells,leftNext,rightNext] using continued

end DynamicLexBFS.PaperWholeSpaceSweep
