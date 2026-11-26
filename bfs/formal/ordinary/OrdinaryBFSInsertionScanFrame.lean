module
public import OrdinaryBFSInsertionScan

@[expose] public section

set_option autoImplicit false

/-! BFS:23–24. Scanning a child can install work under that child, so
the current parent's bucket stays fixed while its entries are emitted.
A monitor bit can be installed only on a vertex with a recorded parent. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionScanFrame
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSInsertionScan
variable {α : Type} [DecidableEq α]

theorem offer_outcome (s t : Queues α) (n : Numbering α)
    (depth : α → Option Nat) (parent : α → Option α) (owner q v : α) (lvl : Nat)
    (out : offer s n depth parent owner q v lvl = some t) :
    t = s ∨ t = schedule s q v lvl (depth v) (decide (parent v = some q)) := by
  by_cases ignored : v = q ∨ s.exclude v = true
  · exact Or.inl (by simpa [offer,ignored] using out.symm)
  · cases seen : depth v with
    | none => exact Or.inr (by simpa [offer,ignored,seen] using out.symm)
    | some d =>
      by_cases lower : parent v = some q ∨ lvl+1 < d
      · exact Or.inr (by simpa [offer,ignored,seen,lower] using out.symm)
      · by_cases equal : d = lvl+1
        · cases old : parent v with
          | none => simp [offer,ignored,seen,equal,old] at out
          | some p =>
            have different : p ≠ q := fun eq => lower (Or.inl (by rw [old,eq]))
            cases test : choose s n owner p q with
            | none => simp [offer,ignored,seen,equal,old,different,test] at out
            | some b =>
              cases b
              · exact Or.inl (by simpa [offer,ignored,seen,equal,old,different,test] using out.symm)
              · exact Or.inr (by simpa [offer,ignored,seen,equal,old,different,test] using out.symm)
        · exact Or.inl (by simpa [offer,ignored,seen,lower,equal] using out.symm)

def MonitorKnown (s : Queues α) (known : α → Prop) : Prop :=
  ∀ v, s.monitor v = true → known v

theorem offer_frame (s t : Queues α) (n : Numbering α)
    (depth : α → Option Nat) (parent : α → Option α) (owner q v : α) (lvl : Nat)
    (known : α → Prop) (before : MonitorKnown s known)
    (parentKnown : ∀ w p, parent w = some p → known w) (different : owner ≠ q)
    (out : offer s n depth parent owner q v lvl = some t) :
    t.here owner = s.here owner ∧ MonitorKnown t known := by
  rcases offer_outcome s t n depth parent owner q v lvl out with unchanged | scheduled
  · subst t
    exact ⟨rfl,before⟩
  · subst t
    by_cases level : depth v = some lvl
    · simp [schedule,level,setRow,different]
      exact before
    · by_cases same : parent v = some q
      · refine ⟨by simp [schedule,level,same],?_⟩
        intro w hit
        by_cases eq : w = v
        · subst w
          exact parentKnown v q same
        · exact before w (by simpa [schedule,level,same,mark,eq] using hit)
      · simpa [schedule,level,same,MonitorKnown] using before

theorem scan_frame (s : Queues α) (out : ScanResult α) (n : Numbering α)
    (depth : α → Option Nat) (parent : α → Option α) (owner q : α) (lvl : Nat) (row : List α)
    (known : α → Prop) (before : MonitorKnown s known)
    (parentKnown : ∀ w p, parent w = some p → known w) (different : owner ≠ q)
    (run : scanRow n depth parent owner q lvl s row = some out) :
    out.queues.here owner = s.here owner ∧ MonitorKnown out.queues known := by
  induction row generalizing s out with
  | nil =>
    cases run
    exact ⟨rfl,before⟩
  | cons v vs ih =>
    cases first : offer s n depth parent owner q v lvl with
    | none => simp [scanRow,first] at run
    | some t =>
      cases rest : scanRow n depth parent owner q lvl t vs with
      | none => simp [scanRow,first,rest] at run
      | some tail =>
        have step := offer_frame s t n depth parent owner q v lvl known before parentKnown different first
        have next := ih t tail step.2 rest
        simp [scanRow,first,rest] at run
        cases run
        exact ⟨next.1.trans step.1,next.2⟩

end DynamicLexBFS.OrdinaryBFSInsertionScanFrame
