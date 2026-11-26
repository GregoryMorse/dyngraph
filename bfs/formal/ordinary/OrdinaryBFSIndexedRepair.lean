module
public import OrdinaryBFSIndexedDispatch
public import OrdinaryBFSBoundaryEdits

@[expose] public section

set_option autoImplicit false

/-! BFS:28–29 and BFS:revised:accounting. The same deletion layer
control consumes the indexed candidate table returned by the prescan.
The row charge accumulates across precisely the windows that terminate. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedRepair
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSIndexedDispatch OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionControl OrdinaryBFSBoundaryEdits
variable {α : Type} [DecidableEq α]

structure RepairWork where
  rows : RowWork
  layers : Nat
  boundaryEdits : Nat

def repairIndexed (r : α) (monitor : α → Bool) (table : Index α) :
    Nat → Sweep α → Option (Final α × RepairWork)
  | 0, _ => none
  | fuel+1, s => do
    let block ← windowIndexed r s.depth monitor table (s.window.last+1-s.window.first) s.window.first s.body
    let closed ← finishIndexed s block.1
    match closed.1 with
    | .done final => return (final,⟨block.2,1,closed.2⟩)
    | .again next =>
      let tail ← repairIndexed r monitor table fuel next
      return (tail.1,⟨block.2.add tail.2.rows,tail.2.layers+1,closed.2+tail.2.boundaryEdits⟩)

theorem repair_refines (r : α) (scan : Scan α) (table : Index α) (model : Represents table scan.candidates)
    (fuel : Nat) (s : Sweep α) :
    (repairIndexed r scan.monitor table fuel s).map Prod.fst = runRepair r scan fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have ordinary := (window_refines r s.depth scan table model
      (s.window.last+1-s.window.first) s.window.first s.body).symm
    cases ran : windowIndexed r s.depth scan.monitor table (s.window.last+1-s.window.first) s.window.first s.body with
    | none =>
      simp only [ran,Option.map_none] at ordinary
      simp [repairIndexed,runRepair,step,ran,ordinary]
    | some block =>
      simp only [ran,Option.map_some] at ordinary
      have baseFinish := (finish_value s block.1).symm
      cases decided : finishIndexed s block.1 with
      | none =>
        simp only [decided,Option.map_none] at baseFinish
        simp [repairIndexed,runRepair,step,ran,ordinary,decided,baseFinish]
      | some closed =>
        obtain ⟨action,edits⟩ := closed
        simp only [decided,Option.map_some] at baseFinish
        cases action with
        | done final => simp [repairIndexed,runRepair,step,ran,ordinary,decided,baseFinish]
        | again next =>
          have refines := (ih next).symm
          cases later : repairIndexed r scan.monitor table fuel next with
          | none =>
            simp only [later,Option.map_none] at refines
            simp [repairIndexed,runRepair,step,ran,ordinary,decided,baseFinish,later,refines]
          | some tail =>
            simp only [later,Option.map_some] at refines
            simp [repairIndexed,runRepair,step,ran,ordinary,decided,baseFinish,later,refines]

theorem repair_work (r : α) (scan : Scan α) (table : Index α) (model : Represents table scan.candidates)
    (fuel : Nat) (s : Sweep α) (out : Final α × RepairWork)
    (ran : repairIndexed r scan.monitor table fuel s = some out) :
    out.2.rows.balanced ∧ 0 < out.2.layers ∧ out.2.layers ≤ fuel ∧
      out.2.layers ≤ out.2.boundaryEdits := by
  induction fuel generalizing s out with
  | zero => simp [repairIndexed] at ran
  | succ fuel ih =>
    cases read : windowIndexed r s.depth scan.monitor table (s.window.last+1-s.window.first) s.window.first s.body with
    | none => simp [repairIndexed,read] at ran
    | some block =>
      have work := (window_work r s.depth scan table model _ _ s.body block read).2
      cases decided : finishIndexed s block.1 with
      | none => simp [repairIndexed,read,decided] at ran
      | some closed =>
        obtain ⟨action,edits⟩ := closed
        obtain ⟨ends,_,count⟩ := finish_edits s block.1 action edits decided
        cases action with
        | done final =>
          have shape : (final,⟨block.2,1,edits⟩) = out := by simpa [repairIndexed,read,decided] using ran
          rw [←shape]
          refine ⟨work,Nat.zero_lt_succ 0,Nat.succ_le_succ (Nat.zero_le _),?_⟩
          change 1 ≤ edits
          change edits = ends.size-s.depth+1 at count
          omega
        | again next =>
          cases later : repairIndexed r scan.monitor table fuel next with
          | none => simp [repairIndexed,read,decided,later] at ran
          | some tail =>
            obtain ⟨balanced,_,limit,boundaries⟩ := ih next tail later
            have shape : (tail.1,⟨block.2.add tail.2.rows,tail.2.layers+1,edits+tail.2.boundaryEdits⟩) = out :=
              by simpa [repairIndexed,read,decided,later] using ran
            rw [←shape]
            refine ⟨row_work_add _ _ work balanced,Nat.zero_lt_succ _,Nat.succ_le_succ limit,?_⟩
            change tail.2.layers+1 ≤ edits+tail.2.boundaryEdits
            change edits = 1 at count
            omega

end DynamicLexBFS.OrdinaryBFSIndexedRepair
