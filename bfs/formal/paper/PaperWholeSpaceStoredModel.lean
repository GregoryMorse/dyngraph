module
public import PaperWholeSpaceStoredPop
public import PaperWholeSpaceSweepCorrespondence

@[expose] public section

/-! The released pop has the source certificate and member model and the
checked live row. The sweep changes no observable certificate field relative
to the old advance from the same input. -/
namespace DynamicLexBFS.PaperWholeSpaceStoredStep
open History CertificateHeap CertificateContext
open PaperWholeSpaceSweep

theorem popped_fields (state : LeafMachine.State Nat) (source v time : Nat) :
    SameFields (popped state source v time).base (PaperStoredSearchPop.popped state source v time).base :=
  ⟨popped_members state source v time,rfl,rfl,rfl⟩

theorem popped_model (state : LeafMachine.State Nat) (source v time : Nat)
    (cells : Nat → List Nat) (order : List Nat) (shape : Shape Nat)
    (model : CertificateMachine.Model state.base cells order shape)
    (front : (IndexedFront.peek state.base.partition).1 = some (source,v))
    (outer : IndexedLinks.Rep (popped state source v time).base.partition.outer 0
      (if (PaperWholeSpaceOuterCallers.dropped state.base.partition).isSome then order.tail else order)) :
    ∃ outShape,
      CertificateMachine.Model (popped state source v time).base (IndexedOwners.eraseMembers cells source v)
        (if (PaperWholeSpaceOuterCallers.dropped state.base.partition).isSome then order.tail else order) outShape ∧
      interpret (IndexedOwners.eraseMembers cells source v) outShape = History.pop v time (interpret cells shape) := by
  obtain ⟨rest,vs,orderEq,cellEq⟩ := IndexedFront.peek_some state.base.partition cells order source v model.partition front
  subst order
  obtain ⟨target,ctx,_,_,correct,history,_⟩ := CertificateMachinePop.pop_correct_cost state.base cells source rest shape v vs time model cellEq
  have drop := PaperWholeSpaceOuterCallers.front_dropped state.base.partition cells source v rest vs model.partition cellEq
  have liveEq : (if (PaperWholeSpaceOuterCallers.dropped state.base.partition).isSome then (source::rest).tail else source::rest)
      = IndexedFront.afterOrder source rest vs := by
    rw [drop]
    by_cases empty : vs=[] <;> simp [IndexedFront.afterOrder,empty]
  rw [liveEq] at outer ⊢
  let raw := (PaperRecordingStep.machinePop state.base source v time).value
  let outShape := plug ctx (CertificatePop.popShape target source state.base.certificate.next v time vs.isEmpty)
  have rawModel : CertificateMachine.Model raw (IndexedOwners.eraseMembers cells source v)
      (IndexedFront.afterOrder source rest vs) outShape := by
    rw [show raw=(CertificateMachinePop.pop state.base source v time).1 from
      (PaperRecordingStep.machinePop_refines state.base source v time).1]
    exact correct
  exact ⟨outShape,PaperWholeSpaceCoreInventory.released_model raw _ _ _ outShape rawModel outer,history⟩

theorem advanced_fields (succ : Nat → List Nat) (state : LeafMachine.State Nat) (source v time : Nat) :
    let next := advanced succ state source v time
    let old := (LeafMachine.advance succ state source v time).1
    SameFields next.base old.base ∧ next.visited=old.visited ∧ next.done=old.done := by
  let current := popped state source v time
  let old := PaperStoredSearchPop.popped state source v time
  have fields := popped_fields state source v time
  have groups : NeighborGroups.groups current.base.partition.members.owner (succ v) =
      NeighborGroups.groups old.base.partition.members.owner (succ v) := by
    change NeighborGroups.groups (popped state source v time).base.partition.members.owner (succ v) =
      NeighborGroups.groups (PaperStoredSearchPop.popped state source v time).base.partition.members.owner (succ v)
    rw [fields.members]
  have same := result_fields (NeighborGroups.groups current.base.partition.members.owner (succ v)) v time
    current.base old.base fields
  rw [groups] at same
  have oldRefine : (PaperRecordingStep.refine old.base (succ v) v time).value =
      (PaperRecordingStep.loop (NeighborGroups.groups old.base.partition.members.owner (succ v)) v time old.base).value := by
    rw [PaperGroupingSource.refine_value,
      (PaperRecordingGroups.group_refines (PaperRecordingGroups.collect old.base.partition.members.owner (succ v)).value).1,
      (PaperRecordingGroups.collect_refines old.base.partition.members.owner (succ v)).1] <;> rfl
  dsimp only
  rw [PaperStoredSearchAdvance.source_advance]
  refine ⟨?_,rfl,rfl⟩
  change SameFields (result (NeighborGroups.groups current.base.partition.members.owner (succ v)) v time current.base)
    (PaperRecordingStep.refine old.base (succ v) v time).value
  rw [groups,oldRefine]
  exact same

end DynamicLexBFS.PaperWholeSpaceStoredStep
