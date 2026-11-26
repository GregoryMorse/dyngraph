module
public import PaperWholeSpaceResume

@[expose] public section

/-! D4: executed grouping, transfer, incoming scans and resumed continuation
derive their cumulative allocation counts. No desired visit or space bound is
input. The dictionaries and persistent record ownership remain caller terms. -/
namespace DynamicLexBFS.PaperWholeSpaceResumeBound
open History CertificateHeap PaperWholeSpacePrepare PaperWholeSpaceResume

theorem collect_size (input : List Nat) : collectAlloc input=128*input.length+128 := by
  induction input with
  | nil => rfl
  | cons v rest ih => simp only [collectAlloc,List.length_cons,ih];omega

theorem collect_bound (owner : Nat → Option Nat) (input : List Nat) :
    collectAlloc input≤128*((NeighborGroups.collect owner input).2+1) := by
  have cost:=NeighborGroups.collect_charge owner input
  rw [collect_size]
  omega

theorem addition_lower (input : List (Nat × Nat)) (state : FringeGrouping.State Nat) :
    5*input.length≤FringeGrouping.additionCost input state := by
  induction input generalizing state with
  | nil => exact Nat.le_refl _
  | cons z rest ih =>
    have tail:=ih (FringeGrouping.add state z)
    simp only [FringeGrouping.additionCost,List.length_cons]
    split <;> omega

theorem group_bound (input : List (Nat × Nat)) :
    groupAlloc input≤128*(FringeGrouping.groupingCost input+3) := by
  have keys:=PaperWholeSpaceGroups.key_count input
  have members:=PaperWholeSpaceGroups.member_count input
  have cost:=addition_lower input FringeGrouping.empty
  have mass:=FringeGrouping.groups_mass input
  have length : (FringeGrouping.groups input).length=
      (FringeGrouping.accumulate input FringeGrouping.empty).keys.length:=by
    simp only [FringeGrouping.groups,List.length_map,List.length_reverse]
  simp only [groupAlloc,FringeGrouping.groupingCost]
  rw [members,mass,length]
  omega

theorem move_positive (state : IndexedCells.State Nat) (v target : Nat) :
    1≤(IndexedCells.move state v target).2 := by
  cases owner : state.owner v with
  | none => simp only [IndexedCells.move,owner];omega
  | some source =>
    simp only [IndexedCells.move,owner]
    split <;> omega

theorem transfer_coverage (target : Nat) (input : List Nat) (state : IndexedCells.State Nat) :
    input.length≤(IndexedCells.transfer target input state).2 := by
  induction input generalizing state with
  | nil => exact Nat.le_refl _
  | cons v rest ih =>
    have first:=move_positive state v target
    have tail:=ih (IndexedCells.move state v target).1
    simp only [IndexedCells.transfer,List.length_cons]
    omega

theorem transfer_size (target : Nat) (input : List Nat) (state : IndexedCells.State Nat) :
    transferAlloc target input state=128*input.length+128 := by
  induction input generalizing state with
  | nil => rfl
  | cons v rest ih => simp only [transferAlloc,List.length_cons,ih];omega

theorem split_coverage (state : CertificateMachine.State Nat) (source : Nat) (hits : List Nat) (pivot time : Nat) :
    hits.length+8≤(CertificateMachine.split state source hits pivot time).2 := by
  have transferred:=transfer_coverage state.nextSlot hits state.partition.members
  simp only [CertificateMachine.split,CertificateHit.split,IndexedRefinement.split]
  omega

theorem loop_bound (rows : Rows) (pivot time : Nat) (state : CertificateMachine.State Nat) :
    loopAlloc rows pivot time state≤128*((CertificateSweep.loop rows pivot time state).2+1) := by
  induction rows generalizing state with
  | nil => exact Nat.le_refl _
  | cons row rest ih =>
    rcases row with ⟨source,hits⟩
    have first:=split_coverage state source hits pivot time
    have tail:=ih (CertificateMachine.split state source hits pivot time).1
    have moved:=transfer_size state.nextSlot hits state.partition.members
    simp only [loopAlloc,splitAlloc,CertificateSweep.loop]
    omega

theorem refine_bound (state : CertificateMachine.State Nat) (neighbors : List Nat) (pivot time : Nat) :
    refineAlloc state neighbors pivot time≤128*((CertificateSweep.refine state neighbors pivot time).2+6) := by
  have collected:=collect_bound state.partition.members.owner neighbors
  have grouped:=group_bound (NeighborGroups.collect state.partition.members.owner neighbors).1
  have loop:=loop_bound (FringeGrouping.groups (NeighborGroups.collect state.partition.members.owner neighbors).1) pivot time state
  simp only [refineAlloc,CertificateSweep.refine]
  omega

theorem pop_positive (state : CertificateMachine.State Nat) (source v time : Nat) :
    2≤(CertificateMachinePop.pop state source v time).2 := by
  simp only [CertificateMachinePop.pop]
  omega

theorem advance_bound (succ : Nat → List Nat) (state : LeafMachine.State Nat) (source v time : Nat) :
    advanceAlloc succ state source v time≤128*((LeafMachine.advance succ state source v time).2+1) := by
  have popped:=pop_positive state.base source v time
  have refined:=refine_bound (CertificateMachinePop.pop state.base source v time).1 (succ v) v time
  simp only [advanceAlloc,LeafMachine.advance,LeafMaintenance.recordDone]
  omega

theorem scan_bound (seen : Nat → Bool) (input : List Nat) :
    scanAlloc seen input≤128*((IndexedReach.scan seen input).2+1) := by
  induction input with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    by_cases found : seen p=true
    · simp only [scanAlloc,IndexedReach.scan,ite_eq_left found];omega
    · simp only [scanAlloc,IndexedReach.scan,ite_eq_right found];omega

theorem test_bound (pred : Nat → List Nat) (r : Nat) (seen : Nat → Bool) (v : Nat) :
    testAlloc pred r seen v≤128*((IndexedReach.test pred r seen v).2+1) := by
  have scan:=scan_bound seen (pred v)
  by_cases root : v=r
  · simp only [testAlloc,IndexedReach.test,ite_eq_left root];omega
  · simp only [testAlloc,IndexedReach.test,ite_eq_right root];omega

theorem finish_bound (succ pred : Nat → List Nat) (r fuel time : Nat) (state : LeafMachine.State Nat) :
    finishAlloc succ pred r fuel time state≤128*((LeafCompletion.finish succ pred r fuel time state).charge+1) := by
  induction fuel generalizing time state with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    have front:=PaperLeafReach.peek_charge_positive state.base.partition
    cases peek : (IndexedFront.peek state.base.partition).1 with
    | none => simp only [finishAlloc,LeafCompletion.finish,peek];omega
    | some pair =>
      rcases pair with ⟨source,v⟩
      have reached:=test_bound pred r state.visited v
      by_cases reachable : (IndexedReach.test pred r state.visited v).1=true
      · have advanced:=advance_bound succ state source v time
        have tail:=ih (time+1) (LeafMachine.advance succ state source v time).1
        simp only [finishAlloc,LeafCompletion.finish,peek,ite_eq_left reachable]
        omega
      · simp only [finishAlloc,LeafCompletion.finish,peek,ite_eq_right reachable]
        omega

end DynamicLexBFS.PaperWholeSpaceResumeBound
