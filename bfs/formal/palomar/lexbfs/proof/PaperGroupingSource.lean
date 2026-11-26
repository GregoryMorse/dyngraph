module
public import PaperGroupingWord

@[expose] public section

/-! Explicit source equations for composition across public module boundaries.
These expose the existing procedure results, not assumed outputs or costs. -/
namespace DynamicLexBFS.PaperGroupingSource

theorem collect_cons (owner : Nat → Option Nat) (v : Nat) (vs : List Nat) :
    (PaperRecordingGroups.collect owner (v::vs)).value=
      match owner v with
      | none => (PaperRecordingGroups.collect owner vs).value
      | some cell => (v,cell)::(PaperRecordingGroups.collect owner vs).value := rfl

theorem refine_value (state : CertificateMachine.State Nat) (neighbors : List Nat) (pivot time : Nat) :
    (PaperRecordingStep.refine state neighbors pivot time).value=
      (PaperRecordingStep.loop
        (PaperRecordingGroups.group (PaperRecordingGroups.collect state.partition.members.owner neighbors).value).value
        pivot time state).value := rfl

theorem advance_value (state : CertificateMachine.State Nat) (source v time : Nat) (neighbors : List Nat) :
    (PaperRecordingStep.advance state source v time neighbors).value=
      (PaperRecordingStep.refine (PaperRecordingStep.machinePop state source v time).value neighbors v time).value := rfl

end DynamicLexBFS.PaperGroupingSource
