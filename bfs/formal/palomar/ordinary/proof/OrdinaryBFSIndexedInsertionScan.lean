module
public import OrdinaryBFSIndexedInsertionQueues
public import OrdinaryBFSInsertionScan

@[expose] public section

set_option autoImplicit false

/-! BFS:23–24 and BFS:revised:accounting. The same successor tests
use indexed membership and ordered queues. Their scan preserves the
abstract queue and counts every inspected entry, including rejected offers. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedInsertionScan
open OrdinaryBFSInsertionQueues OrdinaryBFSNumberingSweep OrdinaryBFSInsertionScan
open OrdinaryBFSIndexedInsertionQueues
variable {α : Type} [DecidableEq α]

def queuedStep (s : Indexed α) (q v : α) (lvl : Nat) (depth : Option Nat) (same : Bool) : Indexed α × Nat :=
  let out := scheduleIndexed s q v lvl depth same
  (out.1,out.2+24)

def offerIndexed (s : Indexed α) (n : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner q v : α) (lvl : Nat) : Option (Indexed α × Nat) :=
  if v = q ∨ s.exclude v = true then some (s,8) else
    let same := decide (parent v = some q)
    match depth v with
    | none => some (queuedStep s q v lvl none same)
    | some d =>
      if parent v = some q ∨ lvl+1 < d then some (queuedStep s q v lvl (some d) same)
      else if d = lvl+1 then do
        let p ← parent v
        let eligible ← chooseIndexed s n owner p q
        return if eligible then queuedStep s q v lvl (some d) same else (s,24)
      else some (s,24)

theorem offer_refines_cost (s : Indexed α) (q : Queues α) (model : Refines s q) (marked : Marked q)
    (n : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner child v : α) (lvl : Nat) (out : Queues α)
    (ran : offer q n depth parent owner child v lvl = some out) :
    ∃ metered, offerIndexed s n depth parent owner child v lvl = some metered ∧ Refines metered.1 out ∧
      metered.2 ≤ 40 ∧ Pays s metered.1 metered.2 := by
  by_cases ignored : v = child ∨ q.exclude v = true
  · have same : q = out := by simpa [offer,ignored] using ran
    subst out
    exact ⟨(s,8),by simp [offerIndexed,model.exclude,ignored],model, by change 8 ≤ 40; decide,pays_same s 8⟩
  · have fresh : q.exclude v = false := Bool.eq_false_iff.mpr (fun h => ignored (.inr h))
    let same := decide (parent v = some child)
    have scheduled (d : Option Nat) (expected : schedule q child v lvl d same = out)
        (acted : offerIndexed s n depth parent owner child v lvl = some (queuedStep s child v lvl d same)) :
        ∃ metered, offerIndexed s n depth parent owner child v lvl = some metered ∧ Refines metered.1 out ∧
          metered.2 ≤ 40 ∧ Pays s metered.1 metered.2 := by
      obtain ⟨fields,units⟩ := schedule_refines s q model marked child v lvl d same fresh
      refine ⟨_,acted,expected ▸ fields,?_,?_⟩
      · change (scheduleIndexed s child v lvl d same).2+24 ≤ 40
        omega
      · change Pays s (scheduleIndexed s child v lvl d same).1 ((scheduleIndexed s child v lvl d same).2+24)
        exact pays_weaken (schedule_journal s child v lvl d same) (by omega)
    have idle (expected : q = out)
        (acted : offerIndexed s n depth parent owner child v lvl = some (s,24)) :
        ∃ metered, offerIndexed s n depth parent owner child v lvl = some metered ∧ Refines metered.1 out ∧
          metered.2 ≤ 40 ∧ Pays s metered.1 metered.2 :=
      ⟨(s,24),acted,expected ▸ model,by change 24 ≤ 40; decide,pays_same s 24⟩
    cases seen : depth v with
    | none =>
      exact scheduled none (by simpa [offer,ignored,seen,same] using ran)
        (by simp [offerIndexed,model.exclude,ignored,seen,same])
    | some d =>
      by_cases now : parent v = some child ∨ lvl+1 < d
      · exact scheduled (some d) (by simpa [offer,ignored,seen,now,same] using ran)
          (by simp [offerIndexed,model.exclude,ignored,seen,now,same])
      · by_cases tied : d = lvl+1
        · cases parentOf : parent v with
          | none => simp [offer,ignored,seen,tied,parentOf] at ran
          | some p =>
            have different : p ≠ child := fun same => now (.inl (parentOf.trans (congrArg some same)))
            have refines := choose_refines s q model n owner p child
            cases eligibility : choose q n owner p child with
            | none => simp [offer,ignored,seen,tied,parentOf,different,eligibility] at ran
            | some eligible =>
              cases eligible with
              | false =>
                exact idle (by simpa [offer,ignored,seen,tied,parentOf,different,eligibility] using ran)
                  (by simp [offerIndexed,model.exclude,ignored,seen,tied,parentOf,different,refines,eligibility])
              | true =>
                exact scheduled (some d)
                  (by simpa [offer,ignored,seen,tied,parentOf,different,eligibility,same] using ran)
                  (by simp [offerIndexed,model.exclude,ignored,seen,tied,parentOf,different,refines,eligibility,same])
        · exact idle (by simpa [offer,ignored,seen,now,tied] using ran)
            (by simp [offerIndexed,model.exclude,ignored,seen,now,tied])

structure MeteredRow (α : Type) where
  queues : Indexed α
  inspected : Nat
  units : Nat

def scanIndexed (n : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner q : α) (lvl : Nat) : Indexed α → List α → Option (MeteredRow α)
  | s, [] => some ⟨s,0,1⟩
  | s, v::vs => do
    let first ← offerIndexed s n depth parent owner q v lvl
    let tail ← scanIndexed n depth parent owner q lvl first.1 vs
    return ⟨tail.queues,tail.inspected+1,first.2+tail.units+8⟩

theorem scan_refines_cost (n : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner child : α) (lvl : Nat) (s : Indexed α) (q : Queues α) (model : Refines s q) (marked : Marked q)
    (row : List α) (spec : ScanResult α) (ran : scanRow n depth parent owner child lvl q row = some spec) :
    ∃ metered, scanIndexed n depth parent owner child lvl s row = some metered ∧
      Refines metered.queues spec.queues ∧ Marked spec.queues ∧ metered.inspected = spec.inspected ∧
      metered.inspected = row.length ∧ metered.units ≤ 48*row.length+1 ∧ Pays s metered.queues metered.units := by
  induction row generalizing s q spec with
  | nil =>
    have shape : (⟨q,0⟩ : ScanResult α) = spec := Option.some.inj ran
    subst spec
    exact ⟨⟨s,0,1⟩,rfl,model,marked,rfl,rfl,by change 1 ≤ 1; decide,pays_same s 1⟩
  | cons v rest ih =>
    cases offered : offer q n depth parent owner child v lvl with
    | none => simp [scanRow,offered] at ran
    | some next =>
      have invariant := (offer_preserves q next marked n depth parent owner child v lvl offered).1
      obtain ⟨first,firstRan,fields,firstUnits,firstPays⟩ := offer_refines_cost s q model marked n depth parent owner child v lvl next offered
      cases continued : scanRow n depth parent owner child lvl next rest with
      | none => simp [scanRow,offered,continued] at ran
      | some finished =>
        have shape : (⟨finished.queues,finished.inspected+1⟩ : ScanResult α) = spec :=
          by simpa [scanRow,offered,continued] using ran
        subst spec
        obtain ⟨tail,tailRan,same,tailMarked,inspected,count,units,tailPays⟩ := ih first.1 next fields invariant finished continued
        refine ⟨⟨tail.queues,tail.inspected+1,first.2+tail.units+8⟩,?_,same,tailMarked,?_,?_,?_,?_⟩
        · simp [scanIndexed,firstRan,tailRan]
        · exact congrArg (·+1) inspected
        · exact congrArg (·+1) count
        · change first.2+tail.units+8 ≤ 48*(rest.length+1)+1
          omega
        · exact pays_join firstPays tailPays (Nat.le_add_right _ _)

end DynamicLexBFS.OrdinaryBFSIndexedInsertionScan
