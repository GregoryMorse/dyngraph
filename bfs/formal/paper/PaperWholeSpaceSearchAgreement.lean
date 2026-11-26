module
public import PaperWholeSpaceStoredLogical
public import PaperWholeSpaceStoredFinish
public import PaperStoredSearchWork
public import InitialSearch

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2500000

/-! D4 and LEX:thm:correct. Clearing retired outer links preserves
the ordered cells inspected by the continuation. Relate both executions
through recursive calls, including the work from their terminal tests. -/
namespace DynamicLexBFS.PaperWholeSpaceStoredFinish
open History CertificateHeap CertificateContext PaperWholeSpaceStoredStep

structure Common (left right : LeafMachine.State Nat) : Prop where
  fields : PaperWholeSpaceSweep.SameFields left.base right.base
  visited : left.visited=right.visited
  done : left.done=right.done
  cells : ∃ cells order shape,
    CertificateMachine.Model left.base cells order shape ∧ CertificateMachine.Model right.base cells order shape

theorem common_refl (s : LeafMachine.State Nat) (seen : List Nat) (history : Tree Nat)
    (model : LeafMachine.Model s seen history) : Common s s := by
  obtain ⟨cells,order,shape,stored,_,_⟩ := model.2
  exact ⟨PaperWholeSpaceSweep.fields_refl s.base,rfl,rfl,⟨cells,order,shape,stored,stored⟩⟩

theorem peek_agrees (left right : LeafMachine.State Nat) (same : Common left right) :
    IndexedFront.peek left.base.partition=IndexedFront.peek right.base.partition := by
  obtain ⟨cells,order,shape,l,r⟩ := same.cells
  cases order with
  | nil => rw [IndexedFront.peek_empty _ cells l.partition,IndexedFront.peek_empty _ cells r.partition]
  | cons c cs =>
    have nonempty := (l.partition.live c).mpr List.mem_cons_self
    cases eq : cells c with
    | nil => exact False.elim (nonempty eq)
    | cons v vs =>
      rw [IndexedFront.peek_front _ cells c cs v vs l.partition eq,
        IndexedFront.peek_front _ cells c cs v vs r.partition eq]

private theorem raw_pop_members (state : CertificateMachine.State Nat) (cell v time : Nat)
    (front : (IndexedFront.peek state.partition).1=some (cell,v)) :
    (PaperRecordingStep.machinePop state cell v time).value.partition.members=
      (PaperRecordingCells.erase state.partition.members v).value := by
  have reply := (PaperRecordingFront.peek_refines state.partition).1.trans front
  simp only [PaperRecordingStep.machinePop,PaperRecordingFront.pop,reply] <;> split <;> rfl

theorem pop_agrees (left right : LeafMachine.State Nat) (same : Common left right) (cell v time : Nat)
    (front : (IndexedFront.peek left.base.partition).1=some (cell,v)) :
    Common (popped left cell v time) (PaperStoredSearchPop.popped right cell v time) := by
  have front' : (IndexedFront.peek right.base.partition).1=some (cell,v) := by
    rw [←peek_agrees left right same]; exact front
  let a := (PaperRecordingStep.machinePop left.base cell v time).value
  let b := (PaperRecordingStep.machinePop right.base cell v time).value
  let l := popped left cell v time
  let rr := PaperStoredSearchPop.popped right cell v time
  have members : a.partition.members=b.partition.members := by
    rw [show a.partition.members=_ from raw_pop_members left.base cell v time front,
      show b.partition.members=_ from raw_pop_members right.base cell v time front',same.fields.members]
  have newFields : PaperWholeSpaceSweep.SameFields a b := by
    refine ⟨members,?_,?_,same.fields.slot⟩
    · change (PaperRecordingStep.certificatePop left.base.certificate ((left.base.cellNode cell).getD 0)
          cell v time (PaperRecordingCells.emptyCell a.partition.members cell).value).value =
        (PaperRecordingStep.certificatePop right.base.certificate ((right.base.cellNode cell).getD 0)
          cell v time (PaperRecordingCells.emptyCell b.partition.members cell).value).value
      rw [same.fields.certificate,same.fields.map,members]
    · change CertificateCellMap.popMap left.base.cellNode cell left.base.certificate.next
          (PaperRecordingCells.emptyCell a.partition.members cell).value =
        CertificateCellMap.popMap right.base.cellNode cell right.base.certificate.next
          (PaperRecordingCells.emptyCell b.partition.members cell).value
      rw [same.fields.map,same.fields.certificate,members]
  have release := popped_fields left cell v time
  have fields : PaperWholeSpaceSweep.SameFields l.base rr.base :=
    ⟨release.members.trans newFields.members,release.certificate.trans newFields.certificate,
      release.map.trans newFields.map,release.slot.trans newFields.slot⟩
  have visited : l.visited=rr.visited := by
    change IndexedReach.mark left.visited v=IndexedReach.mark right.visited v
    rw [same.visited]
  have done : l.done=rr.done := by
    change (PaperLeafStep.recordDone left.base a left.done cell v).value =
      (PaperLeafStep.recordDone right.base b right.done cell v).value
    simp only [PaperLeafStep.recordDone,same.fields.map,same.fields.certificate,same.done,members]
  obtain ⟨cells,order,shape,lModel,rModel⟩ := same.cells
  obtain ⟨tail,vs,orderEq,cellEq⟩ := IndexedFront.peek_some _ cells order cell v lModel.partition front
  subst order
  obtain ⟨leftOrder,leftShape,lStored,legacy⟩ := popped_pair left cell v time cells (cell::tail) shape lModel front
  obtain ⟨_,_,_,_,leftRaw,_,_⟩ := CertificateMachinePop.pop_correct_cost left.base cells cell tail shape v vs time lModel cellEq
  obtain ⟨_,_,_,_,rightRaw,_,_⟩ := CertificateMachinePop.pop_correct_cost right.base cells cell tail shape v vs time rModel cellEq
  have leftEq : (CertificateMachinePop.pop left.base cell v time).1=a :=
    (PaperRecordingStep.machinePop_refines left.base cell v time).1.symm
  have rightEq : (CertificateMachinePop.pop right.base cell v time).1=b :=
    (PaperRecordingStep.machinePop_refines right.base cell v time).1.symm
  rw [leftEq] at leftRaw
  rw [rightEq] at rightRaw
  have orderEq := PartitionIdentity.rep_unique a.partition.outer 0 leftOrder
    (IndexedFront.afterOrder cell tail vs) legacy.partition.outer leftRaw.partition.outer
  obtain ⟨rightShape,rightStored⟩ : ∃ shape,
      CertificateMachine.Model rr.base (IndexedOwners.eraseMembers cells cell v) leftOrder shape :=
    ⟨_,orderEq.symm ▸ rightRaw⟩
  have valid : CertificateRecord.Valid l.base.certificate rightShape := by
    rw [fields.certificate]
    exact rightStored.certificate
  have shapeEq := CertificateIdentity.valid_exact_unique l.base.certificate leftShape rightShape
    lStored.certificate valid lStored.footprint
  exact ⟨fields,visited,done,⟨_,leftOrder,leftShape,lStored,shapeEq.symm ▸ rightStored⟩⟩

theorem advance_agrees (E : Nat → Nat → Bool) (succ : Nat → List Nat)
    (left right : LeafMachine.State Nat) (same : Common left right) (cell v time : Nat)
    (front : (IndexedFront.peek left.base.partition).1=some (cell,v))
    (neighbors : ∀ w,w∈succ v ↔ E v w=true) (unique : (succ v).Nodup) :
    Common (advanced succ left cell v time) (LeafMachine.advance succ right cell v time).1 := by
  let l := popped left cell v time
  let rr := PaperStoredSearchPop.popped right cell v time
  let groups := NeighborGroups.groups l.base.partition.members.owner (succ v)
  have both := pop_agrees left right same cell v time front
  obtain ⟨cells,order,shape,lModel,rModel⟩ := both.cells
  have matching := CertificateSweep.computed_matches l.base cells order shape (succ v) (E v) lModel neighbors unique
  have distinct := NeighborGroups.touched_keys_unique l.base.partition.members.owner (succ v)
  obtain ⟨newOrder,newShape,lNext,rNext⟩ :=
    PaperWholeSpaceSweep.shared_loop_order groups v time (E v) l.base rr.base cells order shape
      lModel rModel both.fields matching distinct
  have groupsEq : groups=NeighborGroups.groups rr.base.partition.members.owner (succ v) := by
    change NeighborGroups.groups l.base.partition.members.owner (succ v)=_
    rw [both.fields.members]
  have refineEq : (PaperRecordingStep.refine rr.base (succ v) v time).value =
      (PaperRecordingStep.loop groups v time rr.base).value := by
    rw [groupsEq,PaperGroupingSource.refine_value,
      (PaperRecordingGroups.group_refines (PaperRecordingGroups.collect rr.base.partition.members.owner (succ v)).value).1,
      (PaperRecordingGroups.collect_refines rr.base.partition.members.owner (succ v)).1] <;> rfl
  rw [PaperStoredSearchAdvance.source_advance]
  change Common (PaperStoredSearchPop.withBase l (PaperWholeSpaceSweep.result groups v time l.base))
    (PaperStoredSearchPop.withBase rr (PaperRecordingStep.refine rr.base (succ v) v time).value)
  rw [refineEq]
  exact ⟨PaperWholeSpaceSweep.result_fields groups v time l.base rr.base both.fields,both.visited,both.done,
    ⟨_,newOrder,newShape,lNext,rNext⟩⟩

theorem source_agrees (E : Nat → Nat → Bool) (succ pred : Nat → List Nat) (r fuel time : Nat)
    (left right : LeafMachine.State Nat) (same : Common left right)
    (neighbors : ∀ v w,w∈succ v ↔ E v w=true) (unique : ∀ v,(succ v).Nodup) :
    let actual := source succ pred r fuel time left
    let reference := LeafCompletion.finish succ pred r fuel time right
    actual.suffix=reference.suffix ∧ Common actual.state reference.state ∧
      actual.work=PaperStoredSearchWork.work succ pred r fuel time right := by
  induction fuel generalizing time left right with
  | zero => exact ⟨rfl,same,rfl⟩
  | succ fuel ih =>
    have heads := congrArg Prod.fst (peek_agrees left right same)
    cases front : (IndexedFront.peek left.base.partition).1 with
    | none =>
      have front' := heads.symm.trans front
      simpa only [source,LeafCompletion.finish,PaperStoredSearchWork.work,front,front'] using
        (show ([] : List Nat)=[] ∧ Common left right ∧ (1 : Nat)=1 from ⟨rfl,same,rfl⟩)
    | some pair =>
      obtain ⟨cell,v⟩ := pair
      have front' := heads.symm.trans front
      have reach := congrArg (fun visited => (IndexedReach.test pred r visited v).1) same.visited
      cases test : (IndexedReach.test pred r left.visited v).1 with
      | false =>
        have test' := reach.symm.trans test
        simp only [source,LeafCompletion.finish,PaperStoredSearchWork.work,front,front',test,test',
          Bool.false_eq_true,ite_false]
        exact ⟨True.intro,same,True.intro⟩
      | true =>
        have test' := reach.symm.trans test
        obtain ⟨suffix,state,charge⟩ := ih (time+1) _ _
          (advance_agrees E succ left right same cell v time front (neighbors v) (unique v))
        simp only [source,LeafCompletion.finish,PaperStoredSearchWork.work,front,front',test,test',ite_true]
        exact ⟨congrArg (List.cons v) suffix,state,congrArg (PaperStoredSearchWork.weight succ pred v + ·) charge⟩

theorem initial_search_agrees (E : Nat → Nat → Bool) (succ pred : Nat → List Nat) (r : Nat) (V : List Nat)
    (root : r∈V) (nodup : V.Nodup)
    (neighbors : ∀ v w,w∈succ v ↔ E v w=true) (unique : ∀ v,(succ v).Nodup) :
    ∃ cell, (IndexedFront.peek (InitialState.start r V).base.partition).1=some (cell,r) ∧
      let initial := InitialState.start r V
      let resumed := source succ pred r V.length 2 (advanced succ initial cell r 1)
      let reference := InitialSearch.search succ pred r V
      r::resumed.suffix=reference.suffix ∧ Common resumed.state reference.state := by
  let initial := InitialState.start r V
  obtain ⟨cell,start⟩ := InitialSearch.start_peek r V root nodup
  have front : (IndexedFront.peek initial.base.partition).1=some (cell,r) := by rw [start]
  have model := InitialState.start_model r V root nodup
  have after := advance_agrees E succ initial initial (common_refl initial [] (Size.initial r V) model)
    cell r 1 front (neighbors r) (unique r)
  have finish := source_agrees E succ pred r V.length 2 _ _ after neighbors unique
  refine ⟨cell,front,?_⟩
  have reply : (InitialSearch.search succ pred r V).suffix =
      r::(LeafCompletion.finish succ pred r V.length 2 (LeafMachine.advance succ initial cell r 1).1).suffix ∧
      (InitialSearch.search succ pred r V).state =
        (LeafCompletion.finish succ pred r V.length 2 (LeafMachine.advance succ initial cell r 1).1).state := by
    have peek : IndexedFront.peek (StoredUpdate.start (InitialState.create r V) (fun _ => none) 0).base.partition =
        (some (cell,r),4) := start
    constructor <;> (unfold InitialSearch.search; dsimp only; rw [peek] <;> rfl)
  exact ⟨(congrArg (List.cons r) finish.1).trans reply.1.symm,reply.2.symm ▸ finish.2.1⟩

end DynamicLexBFS.PaperWholeSpaceStoredFinish
