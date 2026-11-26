module
public import PaperWholeSpaceSweep
public import PaperWholeSpaceOuterPopValid

@[expose] public section

/-! The semantic heap and scalar state of the source sweep are retained.
Releasing off-list slots can only change the outer link store. -/
namespace DynamicLexBFS.PaperWholeSpaceSweep

structure SameFields (left right : CertificateMachine.State Nat) : Prop where
  members : left.partition.members = right.partition.members
  certificate : left.certificate = right.certificate
  map : left.cellNode = right.cellNode
  slot : left.nextSlot = right.nextSlot

theorem fields_refl (state : CertificateMachine.State Nat) : SameFields state state :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem step_fields (left right : CertificateMachine.State Nat) (source : Nat) (hits : List Nat) (pivot time : Nat)
    (h : SameFields left right) :
    SameFields (step left source hits pivot time) (PaperRecordingStep.machineSplit right source hits pivot time).value := by
  have held : (step left source hits pivot time).partition.members =
      (PaperRecordingStep.machineSplit left source hits pivot time).value.partition.members :=
    PaperWholeSpaceOuterCallers.released_members _ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [held]
    change (PaperRecordingCells.transfer left.nextSlot hits left.partition.members).value =
      (PaperRecordingCells.transfer right.nextSlot hits right.partition.members).value
    rw [h.slot,h.members]
  · change (PaperRecordingStep.fork left.certificate ((left.cellNode source).getD 0)
        (.hit pivot) time (.cell left.nextSlot) (.cell source)).value =
      (PaperRecordingStep.fork right.certificate ((right.cellNode source).getD 0)
        (.hit pivot) time (.cell right.nextSlot) (.cell source)).value
    rw [h.certificate,h.map,h.slot]
  · change CertificateCellMap.hitMap left.cellNode source left.nextSlot left.certificate.next =
      CertificateCellMap.hitMap right.cellNode source right.nextSlot right.certificate.next
    rw [h.certificate,h.map,h.slot]
  · change left.nextSlot+1=right.nextSlot+1
    rw [h.slot]

theorem result_fields (groups : List (Nat × List Nat)) (pivot time : Nat)
    (left right : CertificateMachine.State Nat) (h : SameFields left right) :
    SameFields (result groups pivot time left) (PaperRecordingStep.loop groups pivot time right).value := by
  induction groups generalizing left right with
  | nil => exact h
  | cons group rest ih =>
    rcases group with ⟨source,hits⟩
    exact ih (step left source hits pivot time) (PaperRecordingStep.machineSplit right source hits pivot time).value
      (step_fields left right source hits pivot time h)

theorem refine_fields (state : CertificateMachine.State Nat) (neighbors : List Nat) (pivot time : Nat) :
    SameFields (result (NeighborGroups.groups state.partition.members.owner neighbors) pivot time state)
      (PaperRecordingStep.refine state neighbors pivot time).value := by
  rw [PaperGroupingSource.refine_value,
    (PaperRecordingGroups.group_refines (PaperRecordingGroups.collect state.partition.members.owner neighbors).value).1,
    (PaperRecordingGroups.collect_refines state.partition.members.owner neighbors).1]
  exact result_fields (NeighborGroups.groups state.partition.members.owner neighbors) pivot time state state (fields_refl state)

end DynamicLexBFS.PaperWholeSpaceSweep
