module
public import OrdinaryBFSScanLocality

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Express an executed offer in terms of the already written
prefix and the current owner's pending row. This applies when that row
contains several children. The two indexed reads are the real `choose`. -/
namespace DynamicLexBFS.OrdinaryBFSLayerOffer
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues
variable {α : Type} [DecidableEq α]

def eligible (depth : α → Option Nat) (parent : α → Option α) (q : α)
    (lvl : Nat) (written current : List α) (v : α) : Bool :=
  if v = q then false else
    match depth v with
    | none => true
    | some d => if parent v = some q ∨ lvl+1 < d then true else
        if d = lvl+1 then (parent v).any (fun p => decide (p ∉ written ∨ p ∈ current)) else false

theorem eligible_other (depth : α → Option Nat) (parent : α → Option α) (q v : α)
    (lvl : Nat) (written current : List α) (hit : eligible depth parent q lvl written current v = true) :
    v ≠ q := by
  intro equal
  simp [eligible,equal] at hit

theorem eligible_same_level (depth : α → Option Nat) (parent : α → Option α) (q v : α)
    (lvl : Nat) (written current : List α) (same : depth v = some lvl)
    (hit : eligible depth parent q lvl written current v = true) : parent v = some q := by
  have other := eligible_other depth parent q v lvl written current hit
  have different : lvl ≠ lvl+1 := by omega
  have less : ¬lvl+1 < lvl := by omega
  simpa [eligible,other,same,different,less] using hit

theorem offer_decision (base before : Numbering α) (done : List α) (s t : Queues α)
    (depth : α → Option Nat) (parent : α → Option α) (owner q v : α) (lvl : Nat)
    (written : Prefix base before done) (fresh : q ∉ done)
    (positive : ∀ p i, (place before q).index p = some i → 0 < i)
    (step : offer s (place before q) depth parent owner q v lvl = some t) :
    t = if s.exclude v = false ∧
        eligible depth parent q lvl (done ++ [q]) (bucket s.here owner) v = true
      then schedule s q v lvl (depth v) (decide (parent v = some q)) else s := by
  by_cases head : v = q
  · simp [offer,head] at step
    simp [step,eligible,head]
  cases marked : s.exclude v with
  | true =>
    simp [offer,marked] at step
    simp [step]
  | false =>
    cases level : depth v with
    | none =>
      simp [offer,head,marked,level] at step
      simp [eligible,head,level,step]
    | some d =>
      by_cases forced : parent v = some q ∨ lvl+1 < d
      · simp [offer,head,marked,level,forced] at step
        simp [eligible,head,level,forced,step]
      · by_cases tie : d = lvl+1
        · cases old : parent v with
          | none => simp [offer,head,marked,level,old,tie] at step
          | some p =>
            have away : p ≠ q := fun eq => forced (Or.inl (old.trans (congrArg some eq)))
            cases rank : (place before q).index p with
            | none => simp [offer,head,marked,level,old,away,tie,choose,rank] at step
            | some i =>
              have picked := choose_after_write s base before done written owner p q fresh i (positive p i rank) rank
              simp [offer,head,marked,level,old,away,tie,picked] at step
              by_cases prior : p ∉ done ++ [q] ∨ p ∈ bucket s.here owner <;>
                simp [eligible,head,level,old,away,tie,step] <;> simp_all
        · simp [offer,head,marked,level,forced,tie] at step
          simp [eligible,head,level,forced,tie,step]

end DynamicLexBFS.OrdinaryBFSLayerOffer
