module
public import OwnedChildFamily
public import FirstHitStore

@[expose] public section

/-! Raw tree fields and the two indexed child families. A virtual-root
pointer can be a real root edge or a temporary attachment. The separate
root-edge index distinguishes these cases. Presence records the child-list
dictionary keys, including the root and temporarily detached vertices. -/
namespace DynamicLexBFS.VirtualTree
open OwnedChildOwners
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  parent : α → Option α
  level : α → Option Nat
  present : α → Bool
  rootEdge : α → Bool
  children : OwnedChildLists.Heap α
  roots : OwnedChildLists.Heap α

def writeFlag (flags : α → Bool) (v : α) (value : Bool) : α → Bool :=
  fun w => if w = v then value else flags w

def rootParents (r : α) (flags : α → Bool) : α → Option α :=
  fun v => if flags v then some r else none

def parent (r : α) (state : State α) (v : α) : Option α :=
  match state.parent v with
  | none => none
  | some p => if p = r then if state.rootEdge v then some r else none else some p

def fields (r : α) (state : State α) : AuxFields.State α := ⟨parent r state,state.level⟩

structure Model (r : α) (state : State α) : Prop where
  root_present : state.present r = true
  root_parent : state.parent r = none
  root_level : state.level r = some 0
  parent_present : ∀ v p, state.parent v = some p → state.present v = true ∧ state.present p = true
  present_parent : ∀ v, v ≠ r → state.present v = true → ∃ p, state.parent v = some p
  level_present : ∀ v, (∃ n, state.level v = some n) ↔ state.present v = true
  real_root : ∀ v, state.rootEdge v = true → state.parent v = some r
  children : OwnedChildFamily.Model state.children state.parent
  roots : OwnedChildFamily.Model state.roots (rootParents r state.rootEdge)

omit [DecidableEq α] in
theorem absent_parent (r : α) (state : State α) (hm : Model r state) (v : α)
    (hv : state.present v = false) : state.parent v = none := by
  cases hp : state.parent v with
  | none => rfl
  | some p =>
    have hh := (hm.parent_present v p hp).1
    rw [hv] at hh
    cases hh

omit [DecidableEq α] in
theorem absent_level (r : α) (state : State α) (hm : Model r state) (v : α)
    (hv : state.present v = false) : state.level v = none := by
  cases hl : state.level v with
  | none => rfl
  | some n =>
    have hh := (hm.level_present v).mp ⟨n,hl⟩
    rw [hv] at hh
    cases hh

omit [DecidableEq α] in
theorem root_flag (r : α) (state : State α) (hm : Model r state) : state.rootEdge r = false := by
  cases he : state.rootEdge r with
  | false => rfl
  | true =>
    have hp := hm.real_root r he
    rw [hm.root_parent] at hp
    cases hp

omit [DecidableEq α] in
theorem absent_flag (r : α) (state : State α) (hm : Model r state) (v : α)
    (hv : state.present v = false) : state.rootEdge v = false := by
  cases he : state.rootEdge v with
  | false => rfl
  | true =>
    have hp := hm.real_root v he
    rw [absent_parent r state hm v hv] at hp
    cases hp

omit [DecidableEq α] in
theorem absent_children (r : α) (state : State α) (hm : Model r state) (v : α)
    (hv : state.present v = false) : ∀ w, state.parent w ≠ some v := by
  intro w hw
  have hp := (hm.parent_present w v hw).2
  rw [hv] at hp
  cases hp

theorem root_normalized (r : α) (state : State α) (hm : Model r state) : parent r state r = none := by
  simp only [parent,hm.root_parent]

theorem parent_some_raw (r : α) (state : State α) (v p : α) (hv : parent r state v = some p) :
    state.parent v = some p ∧ (p = r → state.rootEdge v = true) := by
  cases hr : state.parent v with
  | none => simp only [parent,hr] at hv; cases hv
  | some q =>
    by_cases hq : q = r
    · subst q
      cases he : state.rootEdge v with
      | false => simp only [parent,hr,ite_true,he,Bool.false_eq_true,ite_false] at hv; cases hv
      | true =>
        have hp : r = p := Option.some.inj (by simpa only [parent,hr,ite_true,he] using hv)
        subst p
        exact ⟨rfl,fun _ => rfl⟩
    · have hp : q = p := Option.some.inj (by simpa only [parent,hr,ite_eq_right hq] using hv)
      subst p
      exact ⟨rfl,fun hh => False.elim (hq hh)⟩

theorem raw_nonroot (r : α) (state : State α) (v p : α) (hp : p ≠ r) :
    parent r state v = some p ↔ state.parent v = some p := by
  constructor
  · intro h
    exact (parent_some_raw r state v p h).1
  · intro h
    simp only [parent,h,ite_eq_right hp]

theorem raw_root (r : α) (state : State α) (hm : Model r state) (v : α) :
    parent r state v = some r ↔ state.rootEdge v = true := by
  constructor
  · intro h
    exact (parent_some_raw r state v r h).2 rfl
  · intro h
    simp only [parent,hm.real_root v h,ite_true,h]

theorem dummy (r : α) (state : State α) (v : α) (hp : state.parent v = some r)
    (hf : state.rootEdge v = false) : parent r state v = none := by
  simp only [parent,hp,ite_true,hf,Bool.false_eq_true,ite_false]

theorem root_parents_write (r v : α) (flags : α → Bool) (value : Bool) :
    rootParents r (writeFlag flags v value) = writeParent (rootParents r flags) v (if value then some r else none) := by
  funext w
  by_cases hw : w = v <;> simp [rootParents,writeFlag,writeParent,hw]

def initial (r : α) : State α × Nat :=
  let main := OwnedChildFamily.initNode OwnedChildLists.empty r
  let roots := OwnedChildFamily.initNode OwnedChildLists.empty r
  (⟨fun _ => none,fun v => if v = r then some 0 else none,
    fun v => decide (v = r),fun _ => false,main.1,roots.1⟩,main.2+roots.2+5)

theorem initial_correct_cost (r : α) : Model r (initial r).1 ∧ (initial r).2 = 9 := by
  have hc := OwnedChildFamily.initialize_correct_cost (OwnedChildLists.empty : OwnedChildLists.Heap α)
    (fun _ => none) r OwnedChildFamily.empty_model (by intro w hh; cases hh)
  constructor
  · constructor
    · simp [initial]
    · rfl
    · simp [initial]
    · intro v p hp
      cases hp
    · intro v hv hp
      have hh : v = r := by simpa only [initial,decide_eq_true_eq] using hp
      exact False.elim (hv hh)
    · intro v
      by_cases hv : v = r <;> simp [initial,hv]
    · intro v hv
      cases hv
    · exact hc.1
    · exact hc.1
  · change (OwnedChildFamily.initNode OwnedChildLists.empty r).2+
      (OwnedChildFamily.initNode OwnedChildLists.empty r).2+5 = 9
    rw [hc.2]

end DynamicLexBFS.VirtualTree
