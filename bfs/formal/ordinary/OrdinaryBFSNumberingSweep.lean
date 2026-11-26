module
public import OrdinaryBFSState

@[expose] public section

set_option autoImplicit false

/-! BFS:22–23 and BFS:28–29. During a layer sweep, writing a vertex at
the cursor overwrites its slot but leaves the displaced vertex's forward
index alone. These are the actual two indexed writes in the appendix.
The ghost prefix identifies which old forward indices are still live. -/
namespace DynamicLexBFS.OrdinaryBFSNumberingSweep
open OrdinaryBFSState
variable {α : Type} [DecidableEq α]

structure Numbering (α : Type) where
  index : PositionStore.Store α
  read : Nat → Option α
  next : Nat
  indexSize : Nat
  readSize : Nat

def fromState (s : State α) (next : Nat) : Numbering α :=
  ⟨s.index, fun i => if i = 0 then none else s.order[i-1]?, next,s.order.length,s.order.length⟩

def place (s : Numbering α) (v : α) : Numbering α :=
  ⟨PositionStore.put s.index v (some s.next),
    fun i => if i = s.next then some v else s.read i, s.next+1,
    s.indexSize + (if s.index v = none then 1 else 0),
    s.readSize + (if s.read s.next = none then 1 else 0)⟩

def emit : Numbering α → List α → Numbering α
  | s, [] => s
  | s, v::vs => emit (place s v) vs

def live (s : Numbering α) (v : α) : Bool :=
  match s.index v with
  | none => false
  | some i => decide (s.read i = some v)

structure Prefix (base s : Numbering α) (done : List α) : Prop where
  next : s.next = done.length+1
  unique : done.Nodup
  readDone : ∀ j, j < done.length → s.read (j+1) = done[j]?
  indexDone : ∀ j v, done[j]? = some v → s.index v = some (j+1)
  readRest : ∀ i, s.next ≤ i → s.read i = base.read i
  indexRest : ∀ v, v ∉ done → s.index v = base.index v
  baseDense : ∀ i, 0 < i → (base.read i ≠ none ↔ i ≤ base.readSize)
  indexSize : s.indexSize = base.indexSize + (done.filter (fun v => decide (base.index v = none))).length
  readSize : s.readSize = max base.readSize done.length

theorem base_inverse (E : α → α → Bool) (r : α) (s : State α) (h : Valid E r s) (next : Nat) :
    (∀ v i, (fromState s next).index v = some i → 0 < i ∧ (fromState s next).read i = some v) ∧
    (∀ j v, s.order[j]? = some v → (fromState s next).index v = some (j+1)) := by
  have inv := inverse E r s h
  constructor
  · intro v i atIndex
    obtain ⟨positive,upper,atPosition⟩ := inv.1 v i atIndex
    have bound : i-1 < s.order.length := by omega
    refine ⟨positive,?_⟩
    rw [Relabel.position_eq s.order r _ bound] at atPosition
    simp [fromState, Nat.ne_of_gt positive, List.getElem?_eq_getElem bound, atPosition]
  · intro j v found
    obtain ⟨bound,point⟩ := List.getElem?_eq_some_iff.mp found
    have atPosition := Relabel.position_eq s.order r j bound
    rw [point] at atPosition
    exact atPosition ▸ inv.2 j bound

theorem base_index_present (E : α → α → Bool) (r : α) (s : State α) (h : Valid E r s)
    (next : Nat) (v : α) : (fromState s next).index v ≠ none ↔ v ∈ s.order := by
  constructor
  · intro indexed
    cases found : (fromState s next).index v with
    | none => exact False.elim (indexed found)
    | some i =>
      obtain ⟨positive,atSlot⟩ := (base_inverse E r s h next).1 v i found
      have read : s.order[i-1]? = some v := by simpa [fromState,Nat.ne_of_gt positive] using atSlot
      exact List.mem_of_getElem? read
  · intro member absent
    obtain ⟨j,inside,point⟩ := List.mem_iff_getElem.mp member
    have found := (base_inverse E r s h next).2 j v (List.getElem?_eq_some_iff.mpr ⟨inside,point⟩)
    rw [absent] at found
    cases found

theorem begin_prefix (E : α → α → Bool) (r : α) (s : State α) (h : Valid E r s)
    (k : Nat) (bound : k ≤ s.order.length) :
    Prefix (fromState s (k+1)) (fromState s (k+1)) (s.order.take k) := by
  have len : (s.order.take k).length = k := by simp [List.length_take, Nat.min_eq_left bound]
  refine ⟨by simp [fromState,len], h.view.bfs.2.1.take, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl,?_,?_,?_⟩
  · intro j before
    have lt : j < k := by omega
    simp [fromState, lt]
  · intro j v found
    have before := (List.getElem?_eq_some_iff.mp found).1
    have lt : j < k := by omega
    exact (base_inverse E r s h (k+1)).2 j v (by simpa [List.getElem?_take, lt] using found)
  · intro i positive
    simp only [fromState,Nat.ne_of_gt positive,ite_false]
    constructor
    · intro stored
      by_cases inside : i-1 < s.order.length
      · omega
      · exact False.elim (stored (List.getElem?_eq_none_iff.mpr (by omega)))
    · intro inside missing
      have after := List.getElem?_eq_none_iff.mp missing
      omega
  · have noNew : ((s.order.take k).filter (fun v => decide ((fromState s (k+1)).index v = none))) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hit
      obtain ⟨member,missing⟩ := List.mem_filter.mp hit
      exact (base_index_present E r s h (k+1) v).mpr (List.mem_of_mem_take member) (of_decide_eq_true missing)
    simp [noNew]
  · simp [fromState,len,Nat.max_eq_left bound]

theorem place_prefix (base s : Numbering α) (done : List α) (h : Prefix base s done)
    (v : α) (fresh : v ∉ done) : Prefix base (place s v) (done ++ [v]) := by
  refine ⟨by simp [place,h.next], ?_, ?_, ?_, ?_, ?_,h.baseDense,?_,?_⟩
  · refine List.nodup_append.mpr ⟨h.unique, by simp, ?_⟩
    intro a ha b hb same
    have bv : b = v := by simpa using hb
    exact fresh (same.trans bv ▸ ha)
  · intro j hbound
    by_cases before : j < done.length
    · have other : j+1 ≠ s.next := by rw [h.next]; omega
      rw [List.getElem?_append_left before]
      simpa [place,other] using h.readDone j before
    · have last : j = done.length := by simp at hbound; omega
      subst j
      simp [place,h.next]
  · intro j w found
    by_cases before : j < done.length
    · rw [List.getElem?_append_left before] at found
      have different : w ≠ v := fun same => fresh (same ▸ List.mem_of_getElem? found)
      simpa [place,PositionStore.put,different] using h.indexDone j w found
    · have bound := (List.getElem?_eq_some_iff.mp found).1
      have last : j = done.length := by simp at bound; omega
      subst j
      have same : v = w := by simpa using found
      subst w
      simp [place,PositionStore.put,h.next]
  · intro i after
    have beyond : s.next < i := by change s.next+1 ≤ i at after; omega
    simpa [place, Nat.ne_of_gt beyond] using h.readRest i (Nat.le_of_lt beyond)
  · intro w absent
    have old : w ∉ done := fun m => absent (List.mem_append_left _ m)
    have different : w ≠ v := fun eq => absent (by simp [eq])
    simpa [place,PositionStore.put,different] using h.indexRest w old
  · simp only [place,List.filter_append,List.length_append,h.indexRest v fresh,h.indexSize,Nat.add_assoc]
    by_cases missing : base.index v = none <;> simp [missing]
  · have positive : 0 < s.next := by rw [h.next]; omega
    have dense := h.baseDense s.next positive
    rw [←h.readRest s.next (Nat.le_refl _)] at dense
    simp only [place,List.length_append,List.length_singleton,h.readSize]
    by_cases oldSlot : done.length < base.readSize
    · have stored : s.read s.next ≠ none := dense.mpr (by rw [h.next]; omega)
      simp [stored,Nat.max_eq_left (show done.length ≤ base.readSize by omega),
        Nat.max_eq_left (show done.length+1 ≤ base.readSize by omega)]
    · have empty : s.read s.next = none := by
        by_cases missing : s.read s.next = none
        · exact missing
        · have within := dense.mp missing
          rw [h.next] at within
          omega
      simp [empty,Nat.max_eq_right (show base.readSize ≤ done.length by omega),
        Nat.max_eq_right (show base.readSize ≤ done.length+1 by omega)]

theorem emit_prefix (base s : Numbering α) (done xs : List α) (h : Prefix base s done)
    (distinct : (done ++ xs).Nodup) : Prefix base (emit s xs) (done ++ xs) := by
  induction xs generalizing s done with
  | nil => simpa [emit] using h
  | cons v vs ih =>
    have split : done ++ (v::vs) = (done ++ [v]) ++ vs := by simp
    rw [split] at distinct ⊢
    have fresh : v ∉ done := fun earlier =>
      (List.nodup_append.mp (List.nodup_append.mp distinct).1).2.2 v earlier v (by simp) rfl
    exact ih (place s v) (done ++ [v]) (place_prefix base s done h v fresh) distinct

theorem live_done (base s : Numbering α) (done : List α) (h : Prefix base s done)
    (v : α) (member : v ∈ done) : live s v = true := by
  obtain ⟨j,bound,point⟩ := List.mem_iff_getElem.mp member
  have atPosition : done[j]? = some v := List.getElem?_eq_some_iff.mpr ⟨bound,point⟩
  simp [live, h.indexDone j v atPosition, h.readDone j bound, atPosition]

theorem live_unwritten (base s : Numbering α) (done : List α) (h : Prefix base s done)
    (v : α) (absent : v ∉ done)
    (inverse : ∀ i, base.index v = some i → 0 < i ∧ base.read i = some v) :
    live s v = true ↔ ∃ i, base.index v = some i ∧ s.next ≤ i := by
  cases indexed : base.index v with
  | none => simp [live, h.indexRest v absent, indexed]
  | some i =>
    have original := inverse i indexed
    simp only [live, h.indexRest v absent, indexed, decide_eq_true_eq, Option.some.injEq]
    constructor
    · intro equal
      refine ⟨i,rfl,Nat.le_of_not_gt ?_⟩
      intro before
      have j : i-1 < done.length := by have width := h.next; omega
      have current := h.readDone (i-1) j
      rw [show i-1+1 = i by omega, equal] at current
      exact absent (List.mem_of_getElem? current.symm)
    · rintro ⟨j,rfl,after⟩
      exact (h.readRest _ after).trans original.2

omit [DecidableEq α] in
theorem numbered_in_prefix (base s : Numbering α) (done : List α) (h : Prefix base s done)
    (v : α) (i : Nat) (index : s.index v = some i) (positive : 0 < i) :
    s.read i = some v ∧ i < s.next ↔ v ∈ done := by
  constructor
  · rintro ⟨equal,before⟩
    have j : i-1 < done.length := by have width := h.next; omega
    have current := h.readDone (i-1) j
    rw [show i-1+1 = i by omega, equal] at current
    exact List.mem_of_getElem? current.symm
  · intro member
    obtain ⟨j,bound,point⟩ := List.mem_iff_getElem.mp member
    have atPosition : done[j]? = some v := List.getElem?_eq_some_iff.mpr ⟨bound,point⟩
    have equal : i = j+1 := Option.some.inj (index.symm.trans (h.indexDone j v atPosition))
    subst i
    exact ⟨(h.readDone j bound).trans atPosition, by rw [h.next]; omega⟩

/-! The stale inverse or greater number disjunction in the insertion
candidate test detects exactly an old parent outside the emitted prefix.
The additional queue membership disjunct is handled by the layer proof. -/
theorem stale_or_after_last_write (base s : Numbering α) (done : List α) (h : Prefix base s done)
    (v parent : α) (fresh : v ∉ done) (i : Nat) (positive : 0 < i)
    (index : (place s v).index parent = some i) :
    ((place s v).read i ≠ some parent ∨ s.next < i) ↔ parent ∉ done ++ [v] := by
  have after := place_prefix base s done h v fresh
  have exactly := numbered_in_prefix base (place s v) (done ++ [v]) after parent i index positive
  have bound : i < (place s v).next ↔ i ≤ s.next := by simp [place]; omega
  rw [bound] at exactly
  constructor
  · rintro (stale | later) member
    · exact stale (exactly.mpr member).1
    · exact Nat.not_lt_of_ge (exactly.mpr member).2 later
  · intro absent
    by_cases current : (place s v).read i = some parent
    · exact Or.inr (Nat.lt_of_not_ge (fun early => absent (exactly.mp ⟨current,early⟩)))
    · exact Or.inl current

def Aligned (s : Numbering α) (xs : List α) : Prop :=
  ∀ j v, xs[j]? = some v → s.index v = some (s.next+j) ∧ s.read (s.next+j) = some v

def advance (s : Numbering α) (n : Nat) : Numbering α := {s with next := s.next+n}

theorem emit_aligned (s : Numbering α) (xs : List α) (aligned : Aligned s xs) :
    emit s xs = advance s xs.length := by
  induction xs generalizing s with
  | nil => simp [emit,advance]
  | cons v vs ih =>
    have first := aligned 0 v (by simp)
    simp only [Nat.add_zero] at first
    have maps : place s v = advance s 1 := by
      unfold place advance
      simp only [first.1,first.2,Option.some_ne_none,ite_false,Nat.add_zero]
      congr 1 <;> funext key
      · by_cases same : key = v
        · subst key; simp [PositionStore.put,first.1]
        · simp [PositionStore.put,same]
      · by_cases same : key = s.next
        · subst key; simp [first.2]
        · simp [same]
    have tail : Aligned (advance s 1) vs := by
      intro j w found
      have old := aligned (j+1) w (by simpa using found)
      simpa [advance,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using old
    rw [emit,maps,ih (advance s 1) tail]
    simp [advance,Nat.add_comm,Nat.add_left_comm]

end DynamicLexBFS.OrdinaryBFSNumberingSweep
