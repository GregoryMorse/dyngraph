module
public import OrdinaryBFSInsertionScratchFlags

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25 and BFS:revised:accounting. Scheduling, pending flags and
indexed eligibility agree with the checked insertion queues. On rotation
the retired row store is erased by enumerating its recorded writes. At
exit the two row stores and the flags are erased. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedInsertionQueues
open OrdinaryBFSInsertionQueues OrdinaryBFSInsertionRowIndex OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionScratchRows (Key appendKeys append_key_bound append_covers ensure_covers empty_covers)
variable {α : Type} [DecidableEq α]

structure Indexed (α : Type) where
  here : Layer α
  later : Layer α
  exclude : α → Bool
  monitor : α → Bool
  laterPending : Bool
  hereLog : List (Key α)
  laterLog : List (Key α)
  flagLog : List α
  retired : Nat

def flags (s : Indexed α) : OrdinaryBFSInsertionScratchFlags.Flags α := ⟨s.exclude,s.monitor⟩

def journalTotal (s : Indexed α) : Nat :=
  s.retired+s.hereLog.length+s.laterLog.length+2*s.flagLog.length

def Pays (old next : Indexed α) (units : Nat) : Prop := journalTotal next ≤ journalTotal old+units

omit [DecidableEq α] in
theorem pays_same (s : Indexed α) (units : Nat) : Pays s s units := by
  unfold Pays
  omega

omit [DecidableEq α] in
theorem pays_weaken {a b : Indexed α} {units budget : Nat} (h : Pays a b units) (bound : units ≤ budget) :
    Pays a b budget := by
  unfold Pays at *
  omega

omit [DecidableEq α] in
theorem pays_join {a b c : Indexed α} {first second budget : Nat}
    (ha : Pays a b first) (hb : Pays b c second) (units : first+second ≤ budget) : Pays a c budget := by
  unfold Pays at *
  omega

structure Refines (s : Indexed α) (q : Queues α) : Prop where
  here : Matches s.here q.here
  later : Matches s.later q.later
  exclude : s.exclude = q.exclude
  monitor : s.monitor = q.monitor
  pending : s.laterPending = q.laterPending
  hereWrites : OrdinaryBFSInsertionScratchRows.Covers s.here s.hereLog
  laterWrites : OrdinaryBFSInsertionScratchRows.Covers s.later s.laterLog
  flagWrites : OrdinaryBFSInsertionScratchFlags.Journal (flags s) s.flagLog
  journalBound : journalTotal s ≤ 9*s.flagLog.length

def startIndexed (x y : α) : Indexed α × Nat :=
  let first := append empty x y
  (⟨first.1,empty,mark (fun _ => false) y,fun _ => false,false,
    appendKeys empty x y,[],[y],0⟩,first.2+4)

theorem start_journal (x y : α) : journalTotal (startIndexed x y).1 = 9 := rfl

theorem start_refines (x y : α) :
    Refines (startIndexed x y).1 (start x y) ∧ (startIndexed x y).2 = 14 := by
  have fresh : y ∉ bucket (fun _ : α => none) x := by simp [bucket]
  obtain ⟨row,cost⟩ := append_matches empty (fun _ => none) x y empty_matches fresh
  have capped : journalTotal (startIndexed x y).1 ≤ 9*(startIndexed x y).1.flagLog.length := by
    change 9 ≤ 9
    decide
  exact ⟨⟨row,empty_matches,rfl,rfl,rfl,append_covers empty [] x y empty_covers,empty_covers,
    OrdinaryBFSInsertionScratchFlags.log_flag _ [] OrdinaryBFSInsertionScratchFlags.empty_journal y false rfl,capped⟩,
    congrArg (· + 4) cost⟩

def rotateIndexed (s : Indexed α) : Indexed α :=
  let cut := OrdinaryBFSInsertionScratchRows.clear s.here s.hereLog
  {s with
    here := s.later
    later := cut.1
    laterPending := false
    hereLog := s.laterLog
    laterLog := []
    retired := s.retired+cut.2}

theorem rotate_journal (s : Indexed α) : journalTotal (rotateIndexed s) = journalTotal s := by
  simp [rotateIndexed,journalTotal,OrdinaryBFSInsertionScratchRows.clear_count]

theorem rotate_refines (s : Indexed α) (q : Queues α) (model : Refines s q) :
    Refines (rotateIndexed s) (rotate q) := by
  have cut : (rotateIndexed s).later = empty := congrArg Prod.fst
    (OrdinaryBFSInsertionScratchRows.clear_correct s.here s.hereLog model.hereWrites)
  refine ⟨model.later,cut.symm ▸ empty_matches,model.exclude,model.monitor,rfl,model.laterWrites,
    cut.symm ▸ empty_covers,model.flagWrites,?_⟩
  rw [rotate_journal]
  exact model.journalBound

def scheduleIndexed (s : Indexed α) (p v : α) (lvl : Nat) (depth : Option Nat) (sameParent : Bool) :
    Indexed α × Nat :=
  let tagged := {s with exclude := mark s.exclude v, flagLog := v::s.flagLog}
  if depth = some lvl then
    let appended := append s.here p v
    ({tagged with here := appended.1, hereLog := appendKeys s.here p v ++ s.hereLog},appended.2+4)
  else if sameParent then
    ({tagged with
      later := ensure s.later p
      monitor := mark s.monitor v
      laterPending := true
      laterLog := Key.present p :: s.laterLog},7)
  else
    let appended := append s.later p v
    ({tagged with
      later := appended.1
      laterPending := true
      laterLog := appendKeys s.later p v ++ s.laterLog},appended.2+6)

theorem schedule_journal (s : Indexed α) (p v : α) (lvl : Nat) (depth : Option Nat) (same : Bool) :
    Pays s (scheduleIndexed s p v lvl depth same).1 9 := by
  have here := append_key_bound s.here p v
  have later := append_key_bound s.later p v
  unfold Pays
  by_cases atLevel : depth = some lvl <;> cases same <;>
    simp [scheduleIndexed,atLevel,journalTotal] <;> omega

theorem schedule_flag_count (s : Indexed α) (p v : α) (lvl : Nat) (depth : Option Nat) (same : Bool) :
    (scheduleIndexed s p v lvl depth same).1.flagLog.length = s.flagLog.length+1 := by
  by_cases atLevel : depth = some lvl <;> cases same <;> simp [scheduleIndexed,atLevel]

theorem schedule_refines (s : Indexed α) (q : Queues α) (model : Refines s q) (invariant : Marked q)
    (p v : α) (lvl : Nat) (depth : Option Nat) (sameParent : Bool) (fresh : q.exclude v = false) :
    Refines (scheduleIndexed s p v lvl depth sameParent).1 (schedule q p v lvl depth sameParent) ∧
      (scheduleIndexed s p v lvl depth sameParent).2 ≤ 16 := by
  have unqueued : ¬ queued q p v := by
    intro hit
    have conflict := invariant.queued p v hit
    rw [fresh] at conflict
    cases conflict
  have freshFlag : (flags s).exclude v = false := by
    change s.exclude v = false
    rw [model.exclude]
    exact fresh
  have flagsNow (watch : Bool) := OrdinaryBFSInsertionScratchFlags.log_flag _ _ model.flagWrites v watch freshFlag
  have potential := schedule_journal s p v lvl depth sameParent
  unfold Pays at potential
  have prior := model.journalBound
  have below : journalTotal (scheduleIndexed s p v lvl depth sameParent).1 ≤
      9*(scheduleIndexed s p v lvl depth sameParent).1.flagLog.length := by
    rw [schedule_flag_count]
    omega
  by_cases here : depth = some lvl
  · obtain ⟨row,cost⟩ := append_matches s.here q.here p v model.here (fun hit => unqueued (.inl hit))
    simp only [scheduleIndexed,schedule,ite_eq_left here]
    exact ⟨⟨row,model.later,congrArg (fun flags => mark flags v) model.exclude,model.monitor,model.pending,
        append_covers s.here s.hereLog p v model.hereWrites,model.laterWrites,flagsNow false,
        by simpa only [scheduleIndexed,ite_eq_left here] using below⟩,
      by simp [cost]⟩
  · cases sameParent with
    | true =>
      simp only [scheduleIndexed,schedule,ite_eq_right here,ite_true]
      exact ⟨⟨model.here,ensure_matches s.later q.later p model.later,
        congrArg (fun flags => mark flags v) model.exclude,congrArg (fun flags => mark flags v) model.monitor,rfl,
        model.hereWrites,ensure_covers s.later s.laterLog p model.laterWrites,flagsNow true,
        by simpa only [scheduleIndexed,ite_eq_right here,ite_true] using below⟩,
        by change 7 ≤ 16; decide⟩
    | false =>
      obtain ⟨row,cost⟩ := append_matches s.later q.later p v model.later (fun hit => unqueued (.inr hit))
      simp only [scheduleIndexed,schedule,ite_eq_right here,Bool.false_eq_true,ite_false]
      exact ⟨⟨model.here,row,congrArg (fun flags => mark flags v) model.exclude,model.monitor,rfl,
        model.hereWrites,append_covers s.later s.laterLog p v model.laterWrites,flagsNow false,
        by simpa only [scheduleIndexed,ite_eq_right here,Bool.false_eq_true,ite_false] using below⟩,by simp [cost]⟩

omit [DecidableEq α] in
theorem journal_on_universe (s : Indexed α) (q : Queues α) (model : Refines s q)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) : journalTotal s ≤ 9*vertices.length := by
  have live := model.flagWrites.distinct.length_le_of_subset (fun v _ => allVertices v)
  have units := model.journalBound
  omega

def closeIndexed (s : Indexed α) : Indexed α :=
  let first := OrdinaryBFSInsertionScratchRows.clear s.here s.hereLog
  let second := OrdinaryBFSInsertionScratchRows.clear s.later s.laterLog
  let bits := OrdinaryBFSInsertionScratchFlags.clear (flags s) s.flagLog
  ⟨first.1,second.1,bits.1.exclude,bits.1.monitor,false,[],[],[],s.retired+first.2+second.2+bits.2⟩

def Closed (s : Indexed α) : Prop :=
  s.here = empty ∧ s.later = empty ∧ flags s = OrdinaryBFSInsertionScratchFlags.empty ∧
    s.hereLog = [] ∧ s.laterLog = [] ∧ s.flagLog = [] ∧ s.laterPending = false

theorem close_refines (s : Indexed α) (q : Queues α) (model : Refines s q) :
    Closed (closeIndexed s) ∧ (closeIndexed s).retired = journalTotal s := by
  have first := OrdinaryBFSInsertionScratchRows.clear_correct s.here s.hereLog model.hereWrites
  have second := OrdinaryBFSInsertionScratchRows.clear_correct s.later s.laterLog model.laterWrites
  have bits := OrdinaryBFSInsertionScratchFlags.clear_correct (flags s) s.flagLog model.flagWrites.covers
  unfold closeIndexed
  rw [first,second,bits]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

def chooseIndexed (s : Indexed α) (n : Numbering α) (owner p q : α) : Option Bool := do
  let i ← n.index p
  let j ← n.index q
  return decide (n.read i ≠ some p ∨ j < i ∨ s.here.table.seen (owner,p) = true)

theorem choose_refines (s : Indexed α) (q : Queues α) (model : Refines s q) (n : Numbering α)
    (owner p child : α) : chooseIndexed s n owner p child = choose q n owner p child := by
  have present := membership_lookup s.here q.here owner p model.here
  cases pAt : n.index p <;> cases childAt : n.index child <;> simp [chooseIndexed,choose,pAt,childAt,present]

end DynamicLexBFS.OrdinaryBFSIndexedInsertionQueues
