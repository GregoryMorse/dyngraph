module
public import OrdinaryBFSMeteredOwner
public import OrdinaryBFSIndexedRepair

@[expose] public section

set_option autoImplicit false

/-! BFS:28–29 and BFS:revised:accounting. Meter the numbered owner loop
and layer loop of the same indexed repair. The fixed scalar allowances
cover cursor reads and arithmetic, dispatch, guard tests and branching.
Boundary work uses the append/write/pop count of the actual finish call. -/
namespace DynamicLexBFS.OrdinaryBFSMeteredRepair
open OrdinaryBFSIndexedDispatch OrdinaryBFSIndexedCandidateRows OrdinaryBFSIndexedRepair
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionScan OrdinaryBFSDeletionControl OrdinaryBFSBoundaryEdits
open OrdinaryBFSMeteredOwner OrdinaryBFSListCharge
variable {α : Type} [DecidableEq α]

def windowMetered (r : α) (level : Nat) (monitor : α → Bool) (table : Index α) :
    Nat → Nat → Body α → Option ((Result α × RowWork) × Nat)
  | 0, _, s => some ((⟨s,[]⟩,⟨0,0,0,0⟩),1)
  | fuel+1, cursor, s => do
    let owner ← s.numbering.read cursor
    let block ← meter r owner level monitor table s
    let rest ← windowMetered r level monitor table fuel (cursor+1) block.1.1.body
    let joined := mapOnto id block.1.1.written rest.1.1.written
    return ((⟨rest.1.1.body,joined.1⟩,block.1.2.add rest.1.2),
      block.2+rest.2+joined.2+8*block.1.2.reads+16)

theorem window_meter_refines (r : α) (level : Nat) (scan : Scan α) (table : Index α)
    (model : Represents table scan.candidates) (fuel cursor : Nat) (s : Body α) :
    (windowMetered r level scan.monitor table fuel cursor s).map Prod.fst =
      windowIndexed r level scan.monitor table fuel cursor s ∧
    ∀ out, windowMetered r level scan.monitor table fuel cursor s = some out →
      out.2 ≤ 96*(out.1.2.childVisits+out.1.2.candidateVisits)+56*out.1.2.owners+1 := by
  induction fuel generalizing cursor s with
  | zero => simp [windowMetered,windowIndexed]
  | succ fuel ih =>
    cases read : s.numbering.read cursor with
    | none => simp [windowMetered,windowIndexed,read]
    | some owner =>
      obtain ⟨firstValue,firstBound⟩ := owner_meter_refines r owner level scan table s model
      cases sent : meter r owner level scan.monitor table s with
      | none =>
        have noDispatch : dispatchIndexed r owner level scan.monitor table s = none := by
          simpa [sent] using firstValue.symm
        simp [windowMetered,windowIndexed,read,sent,noDispatch]
      | some first =>
        have exactly : dispatchIndexed r owner level scan.monitor table s = some first.1 := by
          simpa [sent] using firstValue.symm
        obtain ⟨restValue,restBound⟩ := ih (cursor+1) first.1.1.body
        cases finished : windowMetered r level scan.monitor table fuel (cursor+1) first.1.1.body with
        | none =>
          have noRest : windowIndexed r level scan.monitor table fuel (cursor+1) first.1.1.body = none :=
            by simpa [finished] using restValue.symm
          simp [windowMetered,windowIndexed,read,sent,exactly,finished,noRest]
        | some tail =>
          have tailValue : windowIndexed r level scan.monitor table fuel (cursor+1) first.1.1.body = some tail.1 :=
            by simpa [finished] using restValue.symm
          refine ⟨by simp [windowMetered,windowIndexed,read,sent,exactly,finished,tailValue,mapped_onto],?_⟩
          intro out ran
          have shape : ((⟨tail.1.1.body,first.1.1.written ++ tail.1.1.written⟩,first.1.2.add tail.1.2),
              first.2+tail.2+(5*first.1.1.written.length+1)+8*first.1.2.reads+16) = out := by
            simpa [windowMetered,read,sent,finished,mapped_onto] using ran
          rw [←shape]
          obtain ⟨firstCost,firstWrites⟩ := firstBound first sent
          have tailCost := restBound tail finished
          obtain ⟨ownerCount,rowCount⟩ := dispatch_work r owner level scan table s model first.1 exactly
          unfold RowWork.balanced at rowCount
          change first.2+tail.2+(5*first.1.1.written.length+1)+8*first.1.2.reads+16 ≤
            96*(first.1.2.childVisits+tail.1.2.childVisits+(first.1.2.candidateVisits+tail.1.2.candidateVisits))+
              56*(first.1.2.owners+tail.1.2.owners)+1
          omega

def repairMetered (r : α) (monitor : α → Bool) (table : Index α) :
    Nat → Sweep α → Option ((Final α × RepairWork) × Nat)
  | 0, _ => none
  | fuel+1, s => do
    let block ← windowMetered r s.depth monitor table (s.window.last+1-s.window.first) s.window.first s.body
    let closed ← finishIndexed s block.1.1
    let work := block.2+24+8*closed.2
    match closed.1 with
    | .done final => return ((final,⟨block.1.2,1,closed.2⟩),work)
    | .again next =>
      let tail ← repairMetered r monitor table fuel next
      return ((tail.1.1,⟨block.1.2.add tail.1.2.rows,tail.1.2.layers+1,closed.2+tail.1.2.boundaryEdits⟩),
        work+tail.2)

def repairAllowance (w : RepairWork) : Nat :=
  96*(w.rows.childVisits+w.rows.candidateVisits)+56*w.rows.owners+25*w.layers+8*w.boundaryEdits

theorem repair_meter_refines (r : α) (scan : Scan α) (table : Index α) (model : Represents table scan.candidates)
    (fuel : Nat) (s : Sweep α) :
    (repairMetered r scan.monitor table fuel s).map Prod.fst = repairIndexed r scan.monitor table fuel s ∧
    ∀ out, repairMetered r scan.monitor table fuel s = some out → out.2 ≤ repairAllowance out.1.2 := by
  induction fuel generalizing s with
  | zero => simp [repairMetered,repairIndexed]
  | succ fuel ih =>
    let count := s.window.last+1-s.window.first
    obtain ⟨windowValue,windowBound⟩ := window_meter_refines r s.depth scan table model count s.window.first s.body
    cases visited : windowMetered r s.depth scan.monitor table count s.window.first s.body with
    | none =>
      have noWindow : windowIndexed r s.depth scan.monitor table count s.window.first s.body = none :=
        by simpa [visited] using windowValue.symm
      simp [repairMetered,repairIndexed,←show count = s.window.last+1-s.window.first from rfl,visited,noWindow]
    | some block =>
      have data : windowIndexed r s.depth scan.monitor table count s.window.first s.body = some block.1 :=
        by simpa [visited] using windowValue.symm
      have blockCost := windowBound block visited
      have countEq : count = s.window.last+1-s.window.first := rfl
      cases closed : finishIndexed s block.1.1 with
      | none => simp [repairMetered,repairIndexed,←countEq,visited,data,closed]
      | some record =>
        obtain ⟨action,edits⟩ := record
        cases action with
        | done final =>
          refine ⟨by simp [repairMetered,repairIndexed,←countEq,visited,data,closed],?_⟩
          intro out ran
          have shape : ((final,⟨block.1.2,1,edits⟩),block.2+24+8*edits) = out :=
            by simpa [repairMetered,←countEq,visited,closed] using ran
          rw [←shape]
          change block.2+24+8*edits ≤
            96*(block.1.2.childVisits+block.1.2.candidateVisits)+56*block.1.2.owners+25+8*edits
          omega
        | again next =>
          obtain ⟨tailValue,tailBound⟩ := ih next
          cases later : repairMetered r scan.monitor table fuel next with
          | none =>
            have noTail : repairIndexed r scan.monitor table fuel next = none :=
              by simpa [later] using tailValue.symm
            simp [repairMetered,repairIndexed,←countEq,visited,data,closed,later,noTail]
          | some tail =>
            have plainTail : repairIndexed r scan.monitor table fuel next = some tail.1 :=
              by simpa [later] using tailValue.symm
            refine ⟨by simp [repairMetered,repairIndexed,←countEq,visited,data,closed,later,plainTail],?_⟩
            intro out ran
            have shape : ((tail.1.1,⟨block.1.2.add tail.1.2.rows,tail.1.2.layers+1,edits+tail.1.2.boundaryEdits⟩),
                block.2+24+8*edits+tail.2) = out :=
              by simpa [repairMetered,←countEq,visited,closed,later] using ran
            rw [←shape]
            have cost := tailBound tail later
            simp only [repairAllowance,RowWork.add] at cost ⊢
            omega

end DynamicLexBFS.OrdinaryBFSMeteredRepair
