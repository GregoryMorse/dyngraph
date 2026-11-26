module
public import OrdinaryBFSNumberingSweep

@[expose] public section

set_option autoImplicit false

/-! BFS:23–24. The successful adjacency branch uses two sparse tables,
an exclusion set and a monitor set. A present empty next-layer bucket
records pending work for a monitored child just as a nonempty bucket does
for a reparenting. Lists give an enumeration of each set-valued bucket. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionQueues
open OrdinaryBFSNumberingSweep
variable {α : Type} [DecidableEq α]

structure Queues (α : Type) where
  here : α → Option (List α)
  later : α → Option (List α)
  exclude : α → Bool
  monitor : α → Bool
  laterPending : Bool

def bucket (rows : α → Option (List α)) (p : α) : List α := (rows p).getD []

def setRow (rows : α → Option (List α)) (p : α) (xs : List α) : α → Option (List α) :=
  fun q => if q = p then some xs else rows q

def mark (s : α → Bool) (v : α) : α → Bool := fun w => if w = v then true else s w

def schedule (s : Queues α) (p v : α) (lvl : Nat) (depth : Option Nat) (sameParent : Bool) : Queues α :=
  let tagged := {s with exclude := mark s.exclude v}
  if depth = some lvl then
    {tagged with here := setRow s.here p (bucket s.here p ++ [v])}
  else if sameParent then
    {tagged with later := setRow s.later p (bucket s.later p), monitor := mark s.monitor v, laterPending := true}
  else
    {tagged with later := setRow s.later p (bucket s.later p ++ [v]), laterPending := true}

def start (x y : α) : Queues α :=
  ⟨setRow (fun _ => none) x [y], fun _ => none, mark (fun _ => false) y, fun _ => false,false⟩

def rotate (s : Queues α) : Queues α := {s with here := s.later, later := fun _ => none, laterPending := false}

def queued (s : Queues α) (p v : α) : Prop :=
  v ∈ bucket s.here p ∨ v ∈ bucket s.later p

structure Marked (s : Queues α) : Prop where
  queued : ∀ p v, queued s p v → s.exclude v = true
  monitored : ∀ v, s.monitor v = true → s.exclude v = true
  laterExact : s.laterPending = true ↔ ∃ p, s.later p ≠ none

theorem start_marked (x y : α) : Marked (start x y) := by
  refine ⟨?_,?_,by simp [start]⟩
  · intro p v member
    by_cases same : p = x
    · subst p
      have vy : v = y := by simpa [queued,start,bucket,setRow] using member
      simp [start,mark,vy]
    · simp [queued,start,bucket,setRow,same] at member
  · intro v monitored
    simp [start] at monitored

omit [DecidableEq α] in
theorem rotate_marked (s : Queues α) (h : Marked s) : Marked (rotate s) := by
  refine ⟨?_,h.monitored,by simp [rotate]⟩
  intro p v member
  have later : v ∈ bucket s.later p := by simpa [queued,rotate,bucket] using member
  exact h.queued p v (Or.inr later)

theorem schedule_marks (s : Queues α) (p v : α) (lvl : Nat) (depth : Option Nat) (same : Bool) :
    (schedule s p v lvl depth same).exclude = mark s.exclude v := by
  by_cases sameLevel : depth = some lvl <;> cases same <;> simp [schedule,sameLevel]

theorem schedule_preserves (s : Queues α) (h : Marked s) (p v : α) (lvl : Nat)
    (depth : Option Nat) (same : Bool) : Marked (schedule s p v lvl depth same) := by
  have markKnown (w : α) (old : s.exclude w = true) : mark s.exclude v w = true := by
    by_cases vw : w = v <;> simp [mark,vw,old]
  have newlyMarked : mark s.exclude v v = true := by simp [mark]
  refine ⟨?_,?_,?_⟩
  · intro q w hit
    rw [schedule_marks]
    by_cases vEq : w = v
    · subst w
      exact newlyMarked
    · apply markKnown
      apply h.queued q w
      by_cases qp : q = p
      · subst q
        by_cases d : depth = some lvl <;> cases same <;>
          simpa [queued,schedule,d,bucket,setRow,vEq] using hit
      · by_cases d : depth = some lvl <;> cases same <;>
          simpa [queued,schedule,d,bucket,setRow,qp] using hit
  · intro w watched
    rw [schedule_marks]
    by_cases vEq : w = v
    · subst w
      exact newlyMarked
    · apply markKnown
      apply h.monitored w
      by_cases d : depth = some lvl <;> cases same <;>
        simpa [schedule,d,mark,vEq] using watched
  · by_cases now : depth = some lvl
    · simpa [schedule,now] using h.laterExact
    · have key : (schedule s p v lvl depth same).later p ≠ none := by
        cases same <;> simp [schedule,now,setRow]
      have set : (schedule s p v lvl depth same).laterPending = true := by
        cases same <;> simp [schedule,now]
      exact ⟨fun _ => ⟨p,key⟩,fun _ => set⟩

theorem monitor_enables_next (s : Queues α) (p v : α) (lvl : Nat) (depth : Option Nat)
    (future : depth ≠ some lvl) :
    (schedule s p v lvl depth true).later p = some (bucket s.later p) ∧
      (rotate (schedule s p v lvl depth true)).here p = some (bucket s.later p) ∧
      (schedule s p v lvl depth true).monitor v = true := by
  simp [schedule,rotate,future,setRow,mark]

def choose (s : Queues α) (n : Numbering α) (owner p q : α) : Option Bool := do
  let i ← n.index p
  let j ← n.index q
  return decide (n.read i ≠ some p ∨ j < i ∨ p ∈ bucket s.here owner)

def offer (s : Queues α) (n : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner q v : α) (lvl : Nat) : Option (Queues α) :=
  if v = q ∨ s.exclude v = true then some s else
    let same := decide (parent v = some q)
    match depth v with
    | none => some (schedule s q v lvl none same)
    | some d =>
      if parent v = some q ∨ lvl+1 < d then some (schedule s q v lvl (some d) same)
      else if d = lvl+1 then do
        let p ← parent v
        let eligible ← choose s n owner p q
        return if eligible then schedule s q v lvl (some d) same else s
      else some s

theorem offer_repeated (s : Queues α) (n : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner q v : α) (lvl : Nat) (excluded : s.exclude v = true) :
    offer s n depth parent owner q v lvl = some s := by
  simp [offer,excluded]

theorem offer_preserves (s t : Queues α) (marked : Marked s) (n : Numbering α)
    (depth : α → Option Nat) (parent : α → Option α) (owner q v : α) (lvl : Nat)
    (out : offer s n depth parent owner q v lvl = some t) :
    Marked t ∧ (∀ w, s.exclude w = true → t.exclude w = true) ∧
      (t = s ∨ t.exclude v = true) := by
  have unchanged : Marked s ∧ (∀ w, s.exclude w = true → s.exclude w = true) ∧
      (s = s ∨ s.exclude v = true) := ⟨marked,fun _ h => h,Or.inl rfl⟩
  have changed (d : Option Nat) (same : Bool) :
      Marked (schedule s q v lvl d same) ∧
      (∀ w, s.exclude w = true → (schedule s q v lvl d same).exclude w = true) ∧
      (schedule s q v lvl d same = s ∨ (schedule s q v lvl d same).exclude v = true) := by
    refine ⟨schedule_preserves s marked q v lvl d same,?_,Or.inr ?_⟩
    · intro w yes
      rw [schedule_marks]
      by_cases eq : w = v <;> simp [mark,eq,yes]
    · simp [schedule_marks,mark]
  by_cases ignore : v = q ∨ s.exclude v = true
  · simp [offer,ignore] at out
    subst t
    exact unchanged
  · cases known : depth v with
    | none =>
      simp [offer,ignore,known] at out
      subst t
      exact changed _ _
    | some d =>
      by_cases lower : parent v = some q ∨ lvl+1 < d
      · simp [offer,ignore,known,lower] at out
        subst t
        exact changed _ _
      · by_cases sameLevel : d = lvl+1
        · cases old : parent v with
          | none => simp [offer,ignore,known,sameLevel,old] at out
          | some p =>
            have different : p ≠ q := fun eq => lower (Or.inl (by rw [old,eq]))
            cases test : choose s n owner p q with
            | none => simp [offer,ignore,known,sameLevel,old,different,test] at out
            | some b =>
              cases b <;> simp [offer,ignore,known,sameLevel,old,different,test] at out <;> subst t
              · exact unchanged
              · exact changed _ _
        · simp [offer,ignore,known,lower,sameLevel] at out
          subst t
          exact unchanged

theorem choose_after_write (s : Queues α) (base before : Numbering α) (done : List α)
    (pref : Prefix base before done) (owner p q : α) (new : q ∉ done)
    (i : Nat) (positive : 0 < i) (recorded : (place before q).index p = some i) :
    choose s (place before q) owner p q =
      some (decide (p ∉ done ++ [q] ∨ p ∈ bucket s.here owner)) := by
  have lastIndex : (place before q).index q = some before.next := by simp [place,PositionStore.put]
  have exactRank := stale_or_after_last_write base before done pref q p new i positive recorded
  have compare : ((place before q).read i ≠ some p ∨ before.next < i ∨ p ∈ bucket s.here owner) ↔
      (p ∉ done ++ [q] ∨ p ∈ bucket s.here owner) := by
    rw [←or_assoc,exactRank]
  unfold choose
  rw [recorded,lastIndex]
  apply congrArg some
  by_cases candidate : p ∉ done ++ [q] ∨ p ∈ bucket s.here owner
  · simp only [decide_eq_true (compare.mpr candidate), decide_eq_true candidate]
  · have otherwise : ¬ ((place before q).read i ≠ some p ∨ before.next < i ∨ p ∈ bucket s.here owner) :=
      fun h => candidate (compare.mp h)
    simp only [decide_eq_false otherwise, decide_eq_false candidate]

end DynamicLexBFS.OrdinaryBFSInsertionQueues
