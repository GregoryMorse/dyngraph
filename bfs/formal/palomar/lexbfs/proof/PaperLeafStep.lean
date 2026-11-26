module
public import PaperLeafReach

@[expose] public section

/-! S03.cost/maintenance: actual done-leaf index update, certificate pop,
computed grouping/refinement, adjacency-row access and visited insertion.
These are the advance invoked by LeafCompletion, with identical returned
state. The normalization is derived from executed work, not a cost contract. -/
namespace DynamicLexBFS.PaperLeafStep
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def recordDone (old popped : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (source : Nat) (v : α) : Result (CertificateLeafMap.Map α) :=
  let empty := PaperRecordingCells.emptyCell popped.partition.members source
  let target := (old.cellNode source).getD 0
  ⟨CertificateLeafMap.put done v
      (CertificateLeafMap.poppedHandle target old.certificate.next empty.value),
    empty.words+64,empty.requests+2⟩

theorem recordDone_refines (old popped : CertificateMachine.State α)
    (done : CertificateLeafMap.Map α) (source : Nat) (v : α) :
    (recordDone old popped done source v).value=(LeafMaintenance.recordDone old popped done source v).1 ∧
      units (recordDone old popped done source v) ≤ 256 := by
  have h := PaperRecordingCells.empty_refines popped.partition.members source
  refine ⟨?_,?_⟩
  · simp only [recordDone,h.1,LeafMaintenance.recordDone]
  · simp only [recordDone,units]
    simp only [units] at h
    omega

def advance (succ : α → List α) (state : LeafMachine.State α)
    (source : Nat) (v : α) (time : Nat) : Result (LeafMachine.State α) :=
  let popped := PaperRecordingStep.machinePop state.base source v time
  let indexed := recordDone state.base popped.value state.done source v
  let refined := PaperRecordingStep.refine popped.value (succ v) v time
  ⟨⟨refined.value,IndexedReach.mark state.visited v,indexed.value⟩,
    popped.words+indexed.words+refined.words+64,
    popped.requests+indexed.requests+refined.requests+2⟩

theorem advance_refines (succ : α → List α) (state : LeafMachine.State α)
    (source : Nat) (v : α) (time : Nat) :
    (advance succ state source v time).value=(LeafMachine.advance succ state source v time).1 ∧
      units (advance succ state source v time) ≤ 32768*((succ v).length+1) := by
  have hp := PaperRecordingStep.machinePop_refines state.base source v time
  have hd := recordDone_refines state.base (CertificateMachinePop.pop state.base source v time).1
    state.done source v
  have hr := PaperRecordingStep.refine_refines (CertificateMachinePop.pop state.base source v time).1
    (succ v) v time
  refine ⟨?_,?_⟩
  · simp only [advance,hp.1,hd.1,hr.1,LeafMachine.advance]
  · simp only [advance,hp.1,units]
    simp only [units] at hp hd hr
    omega

theorem advance_charge_covers_row (succ : α → List α) (state : LeafMachine.State α)
    (source : Nat) (v : α) (time : Nat) :
    (succ v).length+1 ≤ (LeafMachine.advance succ state source v time).2 := by
  have h := NeighborGroups.collect_charge
    (CertificateMachinePop.pop state.base source v time).1.partition.members.owner (succ v)
  simp only [LeafMachine.advance,LeafMaintenance.recordDone,CertificateSweep.refine]
  omega

theorem advance_normalizes (succ : α → List α) (state : LeafMachine.State α)
    (source : Nat) (v : α) (time : Nat) :
    units (advance succ state source v time) ≤
      32768*(LeafMachine.advance succ state source v time).2 := by
  have ha := (advance_refines succ state source v time).2
  have hc := advance_charge_covers_row succ state source v time
  omega

end DynamicLexBFS.PaperLeafStep
