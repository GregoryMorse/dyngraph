module
public import PaperRecordingFront
public import PaperRecordingGroups

@[expose] public section

/-! Actual certificate pop, grouped refinement and advancing pivot, with all
fixed record/control work and indexed get/set requests included. Group sizes
and masses come from the computed grouping, not a caller complexity contract. -/
namespace DynamicLexBFS.PaperRecordingStep
open History CertificateHeap PaperVerifierMeter
variable {α : Type}

def fork (state : CertificateRecord.State α) (target : Nat) (kind : Kind α) (time : Nat)
    (left right : CertificateRecord.Child α) : Result (CertificateRecord.State α) :=
  match state.heap target with
  | none => ⟨state,64,1⟩
  | some old =>
      let first := write state.heap state.next (some ⟨target,time,CertificateRecord.childData left⟩)
      let second := write first (state.next+1) (some ⟨target,time,CertificateRecord.childData right⟩)
      let last := write second target
        (some ⟨old.parent,old.born,.branch kind time state.next (state.next+1)⟩)
      ⟨⟨last,state.next+2⟩,128,4⟩

theorem fork_refines (state : CertificateRecord.State α) (target : Nat) (kind : Kind α) (time : Nat)
    (left right : CertificateRecord.Child α) :
    (fork state target kind time left right).value=(CertificateRecord.fork state target kind time left right).1 ∧
      units (fork state target kind time left right) ≤ 256 := by
  cases hs : state.heap target with
  | none => exact ⟨by simp only [fork,CertificateRecord.fork,hs],by simp only [fork,hs,units]; omega⟩
  | some old => exact ⟨by simp only [fork,CertificateRecord.fork,hs],by simp only [fork,hs,units]; omega⟩

def replaceData (state : CertificateRecord.State α) (target : Nat) (value : Data α) :
    Result (CertificateRecord.State α) :=
  match state.heap target with
  | none => ⟨state,64,1⟩
  | some old => ⟨⟨write state.heap target (some ⟨old.parent,old.born,value⟩),state.next⟩,64,2⟩

theorem replace_refines (state : CertificateRecord.State α) (target : Nat) (value : Data α) :
    (replaceData state target value).value=(CertificateRecord.replaceData state target value).1 ∧
      units (replaceData state target value) ≤ 128 := by
  cases hs : state.heap target <;>
    exact ⟨by simp only [replaceData,CertificateRecord.replaceData,hs],by simp only [replaceData,hs,units]; omega⟩

def certificatePop (state : CertificateRecord.State α) (target source : Nat) (v : α) (time : Nat)
    (empty : Bool) : Result (CertificateRecord.State α) :=
  if empty then
    let out := replaceData state target (.done v time)
    ⟨out.value,out.words+64,out.requests⟩
  else
    let out := fork state target (.pop v) time (.done v time) (.cell source)
    ⟨out.value,out.words+64,out.requests⟩

theorem certificatePop_refines (state : CertificateRecord.State α) (target source : Nat)
    (v : α) (time : Nat) (empty : Bool) :
    (certificatePop state target source v time empty).value=(CertificatePop.record state target source v time empty).1 ∧
      units (certificatePop state target source v time empty) ≤ 512 := by
  cases empty with
  | false =>
    have h := fork_refines state target (.pop v) time (.done v time) (.cell source)
    refine ⟨h.1,?_⟩
    simp only [certificatePop,Bool.false_eq_true,ite_false,units]
    simp only [units] at h
    omega
  | true =>
    have h := replace_refines state target (.done v time)
    refine ⟨h.1,?_⟩
    simp only [certificatePop,ite_true,units]
    simp only [units] at h
    omega

variable [DecidableEq α]

def machinePop (state : CertificateMachine.State α) (source : Nat) (v : α) (time : Nat) :
    Result (CertificateMachine.State α) :=
  let target := (state.cellNode source).getD 0
  let removed := PaperRecordingFront.pop state.partition
  let empty := PaperRecordingCells.emptyCell removed.value.2.members source
  let recorded := certificatePop state.certificate target source v time empty.value
  ⟨⟨removed.value.2,recorded.value,
      CertificateCellMap.popMap state.cellNode source state.certificate.next empty.value,state.nextSlot⟩,
    removed.words+empty.words+recorded.words+64,removed.requests+empty.requests+recorded.requests+2⟩

theorem machinePop_refines (state : CertificateMachine.State α) (source : Nat) (v : α) (time : Nat) :
    (machinePop state source v time).value=(CertificateMachinePop.pop state source v time).1 ∧
      units (machinePop state source v time) ≤ 2048 := by
  have hp := PaperRecordingFront.pop_refines state.partition
  have he := PaperRecordingCells.empty_refines (IndexedFront.pop state.partition).2.1.members source
  have hr := certificatePop_refines state.certificate ((state.cellNode source).getD 0) source v time
    (IndexedCells.emptyCell (IndexedFront.pop state.partition).2.1.members source)
  refine ⟨?_,?_⟩
  · simp only [machinePop,hp.1,he.1,hr.1,CertificateMachinePop.pop]
  · simp only [machinePop,hp.1,he.1,units]
    simp only [units] at hp he hr
    omega

def machineSplit (state : CertificateMachine.State α) (source : Nat) (hits : List α) (pivot : α) (time : Nat) :
    Result (CertificateMachine.State α) :=
  let target := (state.cellNode source).getD 0
  let moved := PaperRecordingCells.split state.partition source state.nextSlot hits
  let recorded := fork state.certificate target (.hit pivot) time (.cell state.nextSlot) (.cell source)
  ⟨⟨moved.value,recorded.value,
      CertificateCellMap.hitMap state.cellNode source state.nextSlot state.certificate.next,state.nextSlot+1⟩,
    moved.words+recorded.words+64,moved.requests+recorded.requests+3⟩

theorem machineSplit_refines (state : CertificateMachine.State α) (source : Nat) (hits : List α)
    (pivot : α) (time : Nat) :
    (machineSplit state source hits pivot time).value=(CertificateMachine.split state source hits pivot time).1 ∧
      units (machineSplit state source hits pivot time) ≤ 2048*(hits.length+1) := by
  have hm := PaperRecordingCells.split_refines state.partition source state.nextSlot hits
  have hr := fork_refines state.certificate ((state.cellNode source).getD 0) (.hit pivot) time
    (.cell state.nextSlot) (.cell source)
  refine ⟨?_,?_⟩
  · simp only [machineSplit,hm.1,hr.1,CertificateMachine.split,CertificateHit.split]
  · simp only [machineSplit,units]
    simp only [units] at hm hr
    omega

def rowMass (groups : List (Nat × List α)) : Nat := (groups.map (fun g => g.2.length)).sum

def loop : List (Nat × List α) → α → Nat → CertificateMachine.State α → Result (CertificateMachine.State α)
  | [],_,_,state => ⟨state,64,0⟩
  | (source,hits)::groups,pivot,time,state =>
      let first := machineSplit state source hits pivot time
      let rest := loop groups pivot time first.value
      ⟨rest.value,first.words+rest.words+64,first.requests+rest.requests⟩

theorem loop_refines (groups : List (Nat × List α)) (pivot : α) (time : Nat) (state : CertificateMachine.State α) :
    (loop groups pivot time state).value=(CertificateSweep.loop groups pivot time state).1 ∧
      units (loop groups pivot time state) ≤ 4096*(groups.length+rowMass groups+1) := by
  induction groups generalizing state with
  | nil => exact ⟨rfl,by change 64 ≤ 4096; decide⟩
  | cons group groups ih =>
    rcases group with ⟨source,hits⟩
    have hf := machineSplit_refines state source hits pivot time
    have ht := ih (CertificateMachine.split state source hits pivot time).1
    refine ⟨?_,?_⟩
    · simp only [loop,hf.1,ht.1,CertificateSweep.loop]
    · simp only [loop,hf.1,units,List.length_cons,rowMass,List.map_cons,List.sum_cons]
      simp only [units,rowMass] at hf ht
      omega

def refine (state : CertificateMachine.State α) (neighbors : List α) (pivot : α) (time : Nat) :
    Result (CertificateMachine.State α) :=
  let collected := PaperRecordingGroups.collect state.partition.members.owner neighbors
  let grouped := PaperRecordingGroups.group collected.value
  let out := loop grouped.value pivot time state
  ⟨out.value,collected.words+grouped.words+out.words+64,collected.requests+grouped.requests+out.requests⟩

theorem refine_refines (state : CertificateMachine.State α) (neighbors : List α) (pivot : α) (time : Nat) :
    (refine state neighbors pivot time).value=(CertificateSweep.refine state neighbors pivot time).1 ∧
      units (refine state neighbors pivot time) ≤ 16384*(neighbors.length+1) := by
  let input := (NeighborGroups.collect state.partition.members.owner neighbors).1
  have hc := PaperRecordingGroups.collect_refines state.partition.members.owner neighbors
  have hg := PaperRecordingGroups.group_refines input
  have hl := loop_refines (FringeGrouping.groups input) pivot time state
  have hk := FringeGrouping.groups_length_le input
  have hm : rowMass (FringeGrouping.groups input)=input.length := FringeGrouping.groups_mass input
  have hi : input.length ≤ neighbors.length := by
    change (NeighborGroups.collect state.partition.members.owner neighbors).1.length ≤ neighbors.length
    rw [← hc.1]
    exact hc.2.2
  dsimp only [input] at hg hl hk hm hi
  refine ⟨?_,?_⟩
  · simp only [refine,hc.1,hg.1,hl.1,CertificateSweep.refine]
  · simp only [refine,hc.1,hg.1,units]
    simp only [units,hm] at hc hg hl
    omega

def advance (state : CertificateMachine.State α) (source : Nat) (v : α) (time : Nat) (neighbors : List α) :
    Result (CertificateMachine.State α) :=
  let popped := machinePop state source v time
  let refined := refine popped.value neighbors v time
  ⟨refined.value,popped.words+refined.words+64,popped.requests+refined.requests⟩

theorem advance_refines (state : CertificateMachine.State α) (source : Nat) (v : α) (time : Nat)
    (neighbors : List α) :
    (advance state source v time neighbors).value=(CertificateAdvance.advance state source v time neighbors).1 ∧
      units (advance state source v time neighbors) ≤ 32768*(neighbors.length+1) := by
  have hp := machinePop_refines state source v time
  have hr := refine_refines (CertificateMachinePop.pop state source v time).1 neighbors v time
  refine ⟨?_,?_⟩
  · simp only [advance,hp.1,hr.1,CertificateAdvance.advance]
  · simp only [advance,hp.1,units]
    simp only [units] at hp hr
    omega

end DynamicLexBFS.PaperRecordingStep
