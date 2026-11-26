module
public import OrdinaryBFSDeletionRepairWindow
public import OrdinaryBFSInsertionWindow

@[expose] public section

set_option autoImplicit false

/-! BFS:28–29. Executable control of the deletion sweep. The array write
records the completed owner layer. A nonterminal step uses the actual
write cursor to choose the next owner interval. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionControl
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionRepairWindow
open OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep
variable {α : Type} [DecidableEq α]

structure Sweep (α : Type) where
  body : Body α
  window : Window
  depth : Nat
  ends : Array Nat

structure Final (α : Type) where
  body : Body α
  ends : Array Nat

inductive Action (α : Type) where
  | done : Final α → Action α
  | again : Sweep α → Action α

def recordEnd (ends : Array Nat) (slot boundary : Nat) : Option (Array Nat) :=
  if slot = ends.size then some (ends.push boundary)
  else if slot < ends.size then some (ends.setIfInBounds slot boundary)
  else none

def finish (before : Sweep α) (after : Result α) : Option (Action α) := do
  let ends ← recordEnd before.ends (before.depth-1) before.window.last
  let next := after.body.numbering.next
  if after.body.numbering.readSize < next ∨ next = before.window.last+1 then
    return .done ⟨after.body,ends.extract 0 before.depth⟩
  else
    return .again ⟨after.body,⟨before.body.numbering.next,next-1,next⟩,before.depth+1,ends⟩

def step (r : α) (scan : Scan α) (s : Sweep α) : Option (Action α) := do
  let result ← runWindow r s.depth scan (s.window.last+1-s.window.first) s.window.first s.body
  finish s result

def runRepair (r : α) (scan : Scan α) : Nat → Sweep α → Option (Final α)
  | 0, _ => none
  | fuel+1, s => do
    match ← step r scan s with
    | .done result => return result
    | .again next => runRepair r scan fuel next

theorem record_available (ends : Array Nat) (slot boundary : Nat) (available : slot ≤ ends.size) :
    ∃ changed, recordEnd ends slot boundary = some changed ∧
      changed[slot]? = some boundary ∧
      (∀ k < slot, changed[k]? = ends[k]?) := by
  by_cases fresh : slot = ends.size
  · refine ⟨ends.push boundary,by simp [recordEnd,fresh],?_,?_⟩
    · simp [fresh]
    · intro k earlier
      have ne : k ≠ ends.size := by omega
      simp [Array.getElem?_push,ne]
  · have inBounds : slot < ends.size := by omega
    refine ⟨ends.setIfInBounds slot boundary,by simp [recordEnd,fresh,inBounds],
      Array.getElem?_setIfInBounds_self_of_lt inBounds,?_⟩
    intro k earlier
    exact Array.getElem?_setIfInBounds_ne (by omega)

omit [DecidableEq α] in
theorem continue_capacity (base s t : Numbering α) (done written : List α)
    (before : Prefix base s done) (after : Prefix base t (done ++ written))
    (notFull : t.next ≤ t.readSize) :
    t.readSize = s.readSize := by
  have total : (done ++ written).length < base.readSize := by
    rw [after.next,after.readSize] at notFull
    by_cases small : base.readSize ≤ (done ++ written).length
    · rw [Nat.max_eq_right small] at notFull
      omega
    · omega
  have prior : done.length ≤ base.readSize := by
    simp only [List.length_append] at total
    omega
  rw [before.readSize,after.readSize,Nat.max_eq_left prior,Nat.max_eq_left (Nat.le_of_lt total)]

/-- Natural subtraction is the number of indexed positions still available
from the writing cursor, including the next slot when it is in range. -/
def remaining (s : Sweep α) : Nat := s.body.numbering.readSize+1-s.body.numbering.next

omit [DecidableEq α] in
theorem finish_stops (before : Sweep α) (after : Result α) (ends : Array Nat)
    (recorded : recordEnd before.ends (before.depth-1) before.window.last = some ends)
    (writes : before.body.numbering.next = before.window.last+1)
    (cursor : after.body.numbering.next = before.body.numbering.next + after.written.length) :
    (∃ final, finish before after = some (.done final)) ↔
      after.written = [] ∨ after.body.numbering.readSize < after.body.numbering.next := by
  have empty : after.body.numbering.next = before.window.last+1 ↔ after.written = [] := by
    rw [cursor,writes]
    constructor
    · intro eq
      exact List.length_eq_zero_iff.mp (by omega)
    · intro eq
      simp [eq]
  by_cases stop : after.body.numbering.readSize < after.body.numbering.next ∨
      after.body.numbering.next = before.window.last+1
  · have conditions := stop.imp id empty.1
    exact ⟨fun _ => conditions.symm,fun _ => ⟨⟨after.body,ends.extract 0 before.depth⟩,
      by simp [finish,recorded,stop]⟩⟩
  · constructor
    · rintro ⟨final,h⟩
      simp [finish,recorded,stop] at h
    · intro conditions
      exact (stop (conditions.symm.imp id empty.2)).elim

omit [DecidableEq α] in
theorem finish_continues (base : Numbering α) (before next : Sweep α) (after : Result α)
    (done : List α) (prior : Prefix base before.body.numbering done)
    (written : Prefix base after.body.numbering (done ++ after.written))
    (writes : before.body.numbering.next = before.window.last+1)
    (finished : finish before after = some (.again next)) :
    next.body = after.body ∧ next.depth = before.depth+1 ∧
      next.window.first = before.body.numbering.next ∧ next.window.last+1 = after.body.numbering.next ∧
      next.window.write = next.window.last+1 ∧
      next.window.first ≤ next.window.last ∧
      next.window.last+1-next.window.first = after.written.length ∧
      next.body.numbering.readSize = before.body.numbering.readSize ∧
      remaining next < remaining before := by
  have cursor : after.body.numbering.next = before.body.numbering.next+after.written.length := by
    rw [written.next,prior.next,List.length_append]
    omega
  cases endWrite : recordEnd before.ends (before.depth-1) before.window.last with
  | none => simp [finish,endWrite] at finished
  | some updated =>
    by_cases stop : after.body.numbering.readSize < after.body.numbering.next ∨
        after.body.numbering.next = before.window.last+1
    · simp [finish,endWrite,stop] at finished
    · have exact : (⟨after.body,⟨before.body.numbering.next,after.body.numbering.next-1,after.body.numbering.next⟩,
          before.depth+1,updated⟩ : Sweep α) = next := by simpa [finish,endWrite,stop] using finished
      subst next
      have room : after.body.numbering.next ≤ after.body.numbering.readSize := by
        have limits := fun t => stop (.inl t)
        omega
      have larger : before.body.numbering.next < after.body.numbering.next := by
        have different := fun t => stop (.inr t)
        omega
      have sameCapacity := continue_capacity base before.body.numbering after.body.numbering done after.written
        prior written room
      refine ⟨rfl,rfl,rfl,by dsimp; omega,by dsimp; omega,by dsimp; omega,
        by dsimp; omega,sameCapacity,?_⟩
      simp only [remaining,sameCapacity]
      omega

omit [DecidableEq α] in
theorem new_owner_slots (base : Numbering α) (before next : Sweep α) (after : Result α)
    (done : List α) (prior : Prefix base before.body.numbering done)
    (written : Prefix base after.body.numbering (done ++ after.written))
    (writes : before.body.numbering.next = before.window.last+1)
    (finished : finish before after = some (.again next)) :
    ∀ j < after.written.length, next.body.numbering.read (next.window.first+j) = after.written[j]? := by
  obtain ⟨body,_,first,_,_,_,_,_,_⟩ := finish_continues base before next after done prior written writes finished
  intro j bound
  rw [body,first,prior.next]
  have checked := written.readDone (done.length+j) (by simp only [List.length_append]; omega)
  rw [show done.length+1+j = done.length+j+1 by omega,checked]
  rw [List.getElem?_append_right (by omega)]
  simp

omit [DecidableEq α] in
theorem finish_available (before : Sweep α) (after : Result α) (slot : before.depth-1 ≤ before.ends.size) :
    ∃ action, finish before after = some action := by
  obtain ⟨ends,read,_,_⟩ := record_available before.ends (before.depth-1) before.window.last slot
  by_cases stopped : after.body.numbering.readSize < after.body.numbering.next ∨
      after.body.numbering.next = before.window.last+1
  · refine ⟨.done ⟨after.body,ends.extract 0 before.depth⟩,?_⟩
    simp [finish,read,stopped]
  · refine ⟨.again ⟨after.body,⟨before.body.numbering.next,after.body.numbering.next-1,
        after.body.numbering.next⟩,before.depth+1,ends⟩,?_⟩
    simp [finish,read,stopped]

omit [DecidableEq α] in
theorem finish_done_boundary (before : Sweep α) (after : Result α) (final : Final α)
    (positive : 0 < before.depth) (slot : before.depth-1 ≤ before.ends.size)
    (returned : finish before after = some (.done final)) :
    final.body = after.body ∧ final.ends.size = before.depth ∧
      final.ends[before.depth-1]? = some before.window.last ∧
      ∀ k < before.depth-1, final.ends[k]? = before.ends[k]? := by
  obtain ⟨ends,read,atEnd,earlier⟩ := record_available before.ends (before.depth-1) before.window.last slot
  have stop : after.body.numbering.readSize < after.body.numbering.next ∨
      after.body.numbering.next = before.window.last+1 := by
    apply Classical.byContradiction
    intro continued
    simp [finish,read,continued] at returned
  have output : (⟨after.body,ends.extract 0 before.depth⟩ : Final α) = final := by
    simpa [finish,read,stop] using returned
  subst final
  have room := (Array.getElem?_eq_some_iff.mp atEnd).1
  refine ⟨rfl,?_,?_,?_⟩
  · simp [Array.size_extract,Nat.min_eq_left (show before.depth ≤ ends.size by omega)]
  · simp only [Array.getElem?_extract,Nat.sub_zero,Nat.zero_add,
      ite_eq_left (show before.depth-1 < min before.depth ends.size by omega),atEnd]
  · intro k prior
    simp only [Array.getElem?_extract,Nat.sub_zero,Nat.zero_add,
      ite_eq_left (show k < min before.depth ends.size by omega),earlier k prior]

omit [DecidableEq α] in
theorem finish_again_boundary (before next : Sweep α) (after : Result α)
    (positive : 0 < before.depth) (slot : before.depth-1 ≤ before.ends.size)
    (returned : finish before after = some (.again next)) :
    next.depth = before.depth+1 ∧ next.depth-1 ≤ next.ends.size ∧
      next.ends[before.depth-1]? = some before.window.last ∧
      ∀ k < before.depth-1, next.ends[k]? = before.ends[k]? := by
  obtain ⟨ends,read,atEnd,earlier⟩ := record_available before.ends (before.depth-1) before.window.last slot
  have go : ¬ (after.body.numbering.readSize < after.body.numbering.next ∨
      after.body.numbering.next = before.window.last+1) := by
    intro stopped
    simp [finish,read,stopped] at returned
  have output : (⟨after.body,⟨before.body.numbering.next,after.body.numbering.next-1,
      after.body.numbering.next⟩,before.depth+1,ends⟩ : Sweep α) = next := by
    simpa [finish,read,go] using returned
  subst next
  have room := (Array.getElem?_eq_some_iff.mp atEnd).1
  exact ⟨rfl,by dsimp; omega,atEnd,earlier⟩

end DynamicLexBFS.OrdinaryBFSDeletionControl
