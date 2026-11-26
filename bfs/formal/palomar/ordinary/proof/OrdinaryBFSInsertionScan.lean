module
public import OrdinaryBFSInsertionQueues

@[expose] public section

set_option autoImplicit false

/-! BFS:23–24. The successor loop visits the supplied adjacency row
once, runs the appendix's candidate test on each entry, and threads the
scratch queues through that scan. No other graph rows are inspected. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionScan
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues
variable {α : Type} [DecidableEq α]

structure ScanResult (α : Type) where
  queues : Queues α
  inspected : Nat

def scanRow (n : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner q : α) (lvl : Nat) : Queues α → List α → Option (ScanResult α)
  | s, [] => some ⟨s,0⟩
  | s, v::vs => do
    let t ← offer s n depth parent owner q v lvl
    let out ← scanRow n depth parent owner q lvl t vs
    return ⟨out.queues,out.inspected+1⟩

theorem offer_defined (s : Queues α) (n : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner q v : α) (lvl j : Nat) (qRank : n.index q = some j)
    (oldRank : depth v = some (lvl+1) → ∃ p i, parent v = some p ∧ n.index p = some i) :
    ∃ t, offer s n depth parent owner q v lvl = some t := by
  by_cases ignored : v = q ∨ s.exclude v = true
  · exact ⟨s,by simp [offer,ignored]⟩
  · cases seen : depth v with
    | none =>
      exact ⟨schedule s q v lvl none (decide (parent v = some q)),by simp [offer,ignored,seen]⟩
    | some d =>
      by_cases same : parent v = some q
      · exact ⟨schedule s q v lvl (some d) true,by simp [offer,ignored,seen,same]⟩
      by_cases over : lvl+1 < d
      · exact ⟨schedule s q v lvl (some d) false,by simp [offer,ignored,seen,same,over]⟩
      by_cases target : d = lvl+1
      · obtain ⟨p,i,old,rank⟩ := oldRank (target ▸ seen)
        have different : p ≠ q := fun eq => same (by rw [old,eq])
        refine ⟨if decide (n.read i ≠ some p ∨ j < i ∨ p ∈ bucket s.here owner)
          then schedule s q v lvl (some d) false else s,?_⟩
        simp [offer,ignored,seen,target,choose,old,rank,qRank,different]
      · exact ⟨s,by simp [offer,ignored,seen,same,over,target]⟩

structure Scanned (prior : Queues α) (row : List α) (out : ScanResult α) : Prop where
  count : out.inspected = row.length
  marked : Marked out.queues
  preserves : ∀ v, prior.exclude v = true → out.queues.exclude v = true

theorem scan_correct (n : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner q : α) (lvl : Nat) (s : Queues α) (row : List α) (marked : Marked s)
    (j : Nat) (qRank : n.index q = some j)
    (oldRank : ∀ v ∈ row, depth v = some (lvl+1) → ∃ p i, parent v = some p ∧ n.index p = some i) :
    ∃ out, scanRow n depth parent owner q lvl s row = some out ∧ Scanned s row out := by
  induction row generalizing s with
  | nil => exact ⟨⟨s,0⟩,rfl,rfl,marked,fun _ old => old⟩
  | cons v vs ih =>
    obtain ⟨t,chosen⟩ := offer_defined s n depth parent owner q v lvl j qRank (oldRank v (by simp))
    obtain ⟨ht,preserves,_⟩ := offer_preserves s t marked n depth parent owner q v lvl chosen
    obtain ⟨out,computed,claims⟩ := ih t ht (fun w mem => oldRank w (List.mem_cons_of_mem v mem))
    refine ⟨⟨out.queues,out.inspected+1⟩,?_,?_,claims.marked,?_⟩
    · simp [scanRow,chosen,computed]
    · simp [claims.count]
    · intro w excluded
      exact claims.preserves w (preserves w excluded)

end DynamicLexBFS.OrdinaryBFSInsertionScan
