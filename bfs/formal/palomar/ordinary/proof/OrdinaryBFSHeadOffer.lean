module
public import OrdinaryBFSPostTailScan

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. During the head scan the only current bucket is the
singleton head. For a different recorded parent, the equal-distance
test checks whether that parent is still outside the written prefix. -/
namespace DynamicLexBFS.OrdinaryBFSHeadOffer
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSPostTailScan
variable {α : Type} [DecidableEq α]

def selected (depth : α → Option Nat) (parent : α → Option α) (q : α)
    (lvl : Nat) (written : List α) (v : α) : Bool :=
  if v = q then false else
    match depth v with
    | none => true
    | some d => if parent v = some q ∨ lvl+1 < d then true else
        if d = lvl+1 then (parent v).any (fun p => decide (p ∉ written)) else false

theorem selected_not_head (depth : α → Option Nat) (parent : α → Option α)
    (q : α) (lvl : Nat) (written : List α) (v : α)
    (hit : selected depth parent q lvl written v = true) : v ≠ q := by
  intro eq
  simp [selected,eq] at hit

theorem selected_later (depth : α → Option Nat) (parent : α → Option α)
    (q : α) (lvl : Nat) (written : List α) (v : α)
    (apart : depth v = some lvl → parent v ≠ some q)
    (hit : selected depth parent q lvl written v = true) : depth v ≠ some lvl := by
  intro level
  have less : ¬lvl+1 < lvl := by omega
  have neq : lvl ≠ lvl+1 := by omega
  simp [selected,selected_not_head depth parent q lvl written v hit,level,apart level,less,neq] at hit

theorem offer_at_head (base before : Numbering α) (done : List α) (s t : Queues α)
    (depth : α → Option Nat) (parent : α → Option α) (owner q v : α) (lvl : Nat)
    (written : Prefix base before done) (fresh : q ∉ done) (singleton : bucket s.here owner = [q])
    (positive : ∀ p i, (place before q).index p = some i → 0 < i)
    (step : offer s (place before q) depth parent owner q v lvl = some t) :
    t = if s.exclude v = false ∧ selected depth parent q lvl (done ++ [q]) v = true
      then schedule s q v lvl (depth v) (decide (parent v = some q)) else s := by
  by_cases head : v = q
  · simp [offer,head] at step
    simp [step,selected,head]
  cases marked : s.exclude v with
  | true =>
    simp [offer,marked] at step
    simp [step,marked]
  | false =>
    cases level : depth v with
    | none =>
      simp [offer,head,marked,level] at step
      simp [selected,head,marked,level,step]
    | some d =>
      by_cases forced : parent v = some q ∨ lvl+1 < d
      · simp [offer,head,marked,level,forced] at step
        simp [selected,head,marked,level,forced,step]
      · by_cases tie : d = lvl+1
        · cases old : parent v with
          | none => simp [offer,head,marked,level,old,forced,tie] at step
          | some p =>
            have away : p ≠ q := fun eq => forced (Or.inl (old.trans (congrArg some eq)))
            cases rank : (place before q).index p with
            | none => simp [offer,head,marked,level,old,away,tie,choose,rank] at step
            | some i =>
              have test := choose_after_write s base before done written owner p q fresh i (positive p i rank) rank
              rw [singleton] at test
              have chosen : choose s (place before q) owner p q = some (decide (p ∉ done ++ [q])) := by
                simpa [away] using test
              simp [offer,head,marked,level,old,away,tie,chosen] at step
              by_cases prior : p ∉ done ++ [q] <;> simp [selected,head,marked,level,old,away,tie,prior,step]
        · simp [offer,head,marked,level,forced,tie] at step
          simp [selected,head,marked,level,forced,tie,step]

end DynamicLexBFS.OrdinaryBFSHeadOffer
