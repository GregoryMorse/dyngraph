module
public import OrdinaryBFSDeletionScan
public import OrdinaryBFSIndexedCandidateRows

@[expose] public section

set_option autoImplicit false

/-! BFS:27 and BFS:revised:accounting. Each incoming entry uses the
linked candidate table and the same ancestor test as the deletion sweep.
The projected state contains exactly the original ordered candidates. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedIncoming
open OrdinaryBFSState OrdinaryBFSDeletionScan OrdinaryBFSDeletionAncestor
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSDeletionCandidateTable
variable {α : Type} [DecidableEq α]

structure Buffer (α : Type) where
  table : Index α
  monitor : α → Bool
  unreachable : α → Bool
  reverseLog : List α

def project (s : Buffer α) (rows : α → List α) : Scan α :=
  ⟨rows,s.monitor,s.unreachable,s.reverseLog⟩

structure Counts where
  examined : Nat
  ancestorReads : Nat
  units : Nat

def plus (a b : Counts) : Counts :=
  ⟨a.examined+b.examined,a.ancestorReads+b.ancestorReads,a.units+b.units⟩

def predecessor (old : State α) (bound : Nat) (top q : α) (s : Buffer α) (z : α) : Buffer α × Counts :=
  if z = q ∨ old.parent z = none then (s,⟨1,0,3⟩) else
    let walk := ancestor old.parent top bound z
    let queued := add s.table z q
    let watched := !walk.1 || (s.monitor z && !s.unreachable z)
    ({s with table := queued.1, monitor := if watched then mark s.monitor q else s.monitor},
      ⟨1,walk.2,9+queued.2+3*walk.2⟩)

def incoming (old : State α) (bound : Nat) (top q : α) :
    Buffer α → List α → Buffer α × Counts
  | s, [] => (s,⟨0,0,0⟩)
  | s, z::rest =>
    let first := predecessor old bound top q s z
    let tail := incoming old bound top q first.1 rest
    (tail.1,plus first.2 tail.2)

theorem predecessor_refines (old : State α) (bound : Nat) (top q : α) (s : Buffer α) (z : α)
    (rows : α → List α) (input : Represents s.table rows) (sameBound : bound = old.order.length) :
    let result := predecessor old bound top q s z
    let spec := visitPred old top q (project s rows) z
    Represents result.1.table spec.candidates ∧ project result.1 spec.candidates = spec ∧
      result.2.examined = 1 ∧ result.2.units ≤ 18*result.2.examined+3*result.2.ancestorReads := by
  subst bound
  by_cases skip : z = q ∨ old.parent z = none
  · simpa [predecessor,visitPred,skip,project] using input
  · obtain ⟨added,count⟩ := add_correct_cost s.table rows z q input
    simp only [predecessor,visitPred,ite_eq_right skip]
    refine ⟨added,by trivial,by trivial,?_⟩
    have limited : (add s.table z q).2 ≤ 9 := by
      rw [count]
      split <;> decide
    change 9+(add s.table z q).2+3*(ancestor old.parent top old.order.length z).2 ≤
      18+3*(ancestor old.parent top old.order.length z).2
    omega

theorem incoming_refines (old : State α) (bound : Nat) (top q : α) (s : Buffer α)
    (pred : List α) (rows : α → List α) (input : Represents s.table rows) (sameBound : bound = old.order.length) :
    let result := incoming old bound top q s pred
    let spec := visitIncoming old top q (project s rows) pred
    Represents result.1.table spec.candidates ∧ project result.1 spec.candidates = spec ∧
      result.2.examined = pred.length ∧ result.2.units ≤ 18*result.2.examined+3*result.2.ancestorReads := by
  induction pred generalizing s rows with
  | nil =>
    simpa [incoming,visitIncoming,project] using input
  | cons z rest ih =>
    let first := predecessor old bound top q s z
    let spec := visitPred old top q (project s rows) z
    let tail := incoming old bound top q first.1 rest
    obtain ⟨table,projected,examined,spent⟩ := predecessor_refines old bound top q s z rows input sameBound
    change Represents first.1.table spec.candidates at table
    change project first.1 spec.candidates = spec at projected
    change first.2.examined = 1 at examined
    change first.2.units ≤ 18*first.2.examined+3*first.2.ancestorReads at spent
    obtain ⟨same,ordered,len,total⟩ := ih first.1 spec.candidates table
    change tail.2.examined = rest.length at len
    change tail.2.units ≤ 18*tail.2.examined+3*tail.2.ancestorReads at total
    simp only [incoming,visitIncoming]
    change Represents tail.1.table (visitIncoming old top q spec rest).candidates ∧
      project tail.1 (visitIncoming old top q spec rest).candidates = visitIncoming old top q spec rest ∧
      first.2.examined+tail.2.examined = rest.length+1 ∧
      first.2.units+tail.2.units ≤ 18*(first.2.examined+tail.2.examined)+3*(first.2.ancestorReads+tail.2.ancestorReads)
    rw [←projected]
    exact ⟨same,ordered,by omega,by omega⟩

end DynamicLexBFS.OrdinaryBFSIndexedIncoming
