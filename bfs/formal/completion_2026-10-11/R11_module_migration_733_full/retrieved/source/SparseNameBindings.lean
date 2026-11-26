module
public import SparsePoolSupport

@[expose] public section


set_option autoImplicit false

/-! Logical fresh names are proof data. The physical projection uses
only the actual interval allocator and physical release arguments.
The two association functions and the logical counter are annotations;
they are not runtime dictionaries with unbounded word keys or values.
Reservations include retained references, not just current payloads.
An allocation cannot reuse an address whose binding is still retained. -/
namespace DynamicLexBFS.SparseNameBindings

abbrev Association := Nat → Option Nat

def Inverse (forward reverse : Association) : Prop :=
  ∀ logical physical, forward logical=some physical ↔ reverse physical=some logical

theorem extend_inverse (forward reverse : Association) (logical physical : Nat)
    (hi : Inverse forward reverse) (hl : forward logical=none) (hp : reverse physical=none) :
    Inverse (SparseIntervalPool.set forward logical (some physical))
      (SparseIntervalPool.set reverse physical (some logical)) := by
  intro other address
  by_cases ho : other=logical
  · subst other
    by_cases ha : address=physical
    · subst address
      simp only [SparseIntervalPool.set,ite_eq_left]
    · have hn : reverse address≠some logical := by
        intro h
        have hf := (hi logical address).mpr h
        rw [hl] at hf
        cases hf
      simp only [SparseIntervalPool.set,ite_eq_left,ite_eq_right ha]
      constructor
      · intro h; exact False.elim (ha (Option.some.inj h).symm)
      · intro h; exact False.elim (hn h)
  · by_cases ha : address=physical
    · subst address
      have hn : forward other≠some physical := by
        intro h
        have hr := (hi other physical).mp h
        rw [hp] at hr
        cases hr
      simp only [SparseIntervalPool.set,ite_eq_right ho,ite_eq_left]
      constructor
      · intro h; exact False.elim (hn h)
      · intro h; exact False.elim (ho (Option.some.inj h).symm)
    · simpa only [SparseIntervalPool.set,ite_eq_right ho,ite_eq_right ha] using hi other address

theorem clear_inverse (forward reverse : Association) (logical physical : Nat)
    (hi : Inverse forward reverse) (hp : reverse physical=some logical) :
    Inverse (SparseIntervalPool.set forward logical none)
      (SparseIntervalPool.set reverse physical none) := by
  have hl := (hi logical physical).mpr hp
  intro other address
  by_cases ho : other=logical
  · subst other
    by_cases ha : address=physical
    · subst address
      simp only [SparseIntervalPool.set,ite_eq_left]
      constructor <;> intro h <;> cases h
    · have hn : reverse address≠some logical := by
        intro h
        have hf := (hi logical address).mpr h
        have he : physical=address := Option.some.inj (hl.symm.trans hf)
        exact ha he.symm
      simp only [SparseIntervalPool.set,ite_eq_left,ite_eq_right ha]
      constructor
      · intro h; cases h
      · intro h; exact False.elim (hn h)
  · by_cases ha : address=physical
    · subst address
      have hn : forward other≠some physical := by
        intro h
        have hr := (hi other physical).mp h
        have he : logical=other := Option.some.inj (hp.symm.trans hr)
        exact ho he.symm
      simp only [SparseIntervalPool.set,ite_eq_right ho,ite_eq_left]
      constructor
      · intro h; exact False.elim (hn h)
      · intro h; cases h
    · simpa only [SparseIntervalPool.set,ite_eq_right ho,ite_eq_right ha] using hi other address

structure State where
  pool : SparseIntervalPool.State
  forward : Association
  reverse : Association
  next : Nat

structure Model (state : State) (live starts : List Nat) : Prop where
  pool : SparseIntervalModel.Model state.pool live starts
  inverse : Inverse state.forward state.reverse
  reserved : ∀ physical, state.pool.live physical=true ↔ ∃ logical,state.reverse physical=some logical
  positive : 1≤state.next
  logicalBounds : ∀ logical physical,state.forward logical=some physical → 1≤logical ∧ logical<state.next

def empty : State := ⟨SparseIntervalPool.empty,fun _ => none,fun _ => none,1⟩

def reserve (state : State) : State × Nat :=
  let allocated := SparseIntervalPool.allocate state.pool
  (⟨allocated.state,
    SparseIntervalPool.set state.forward state.next (some allocated.handle),
    SparseIntervalPool.set state.reverse allocated.handle (some state.next),state.next+1⟩,
    allocated.handle)

def release (state : State) (physical : Nat) : State :=
  ⟨(SparseIntervalPool.release state.pool physical).1,
    match state.reverse physical with
    | none => state.forward
    | some logical => SparseIntervalPool.set state.forward logical none,
    SparseIntervalPool.set state.reverse physical none,state.next⟩

theorem next_absent (state : State) (live starts : List Nat) (hm : Model state live starts) :
    state.forward state.next=none := by
  cases hr : state.forward state.next with
  | none => rfl
  | some physical =>
    have hb := hm.logicalBounds state.next physical hr
    omega

theorem allocated_unbound (state : State) (live starts : List Nat) (hm : Model state live starts) :
    state.reverse (SparseIntervalPool.allocate state.pool).handle=none := by
  have hf := (SparseAllocateModel.fresh state.pool live starts hm.pool).2.2.1
  cases hr : state.reverse (SparseIntervalPool.allocate state.pool).handle with
  | none => rfl
  | some logical =>
    have ht := (hm.reserved _).mpr ⟨logical,hr⟩
    rw [hf] at ht
    cases ht

theorem reserve_model (state : State) (live starts : List Nat) (hm : Model state live starts) :
    ∃ nextStarts,Model (reserve state).1 ((reserve state).2::live) nextStarts := by
  obtain ⟨nextStarts,hpool⟩ := SparseAllocateModel.model state.pool live starts hm.pool
  have hl := next_absent state live starts hm
  have hp := allocated_unbound state live starts hm
  refine ⟨nextStarts,⟨hpool,extend_inverse _ _ _ _ hm.inverse hl hp,?_,?_,?_⟩⟩
  · intro address
    change (SparseIntervalPool.allocate state.pool).state.live address=true ↔
      ∃ logical,SparseIntervalPool.set state.reverse
        (SparseIntervalPool.allocate state.pool).handle (some state.next) address=some logical
    rw [hpool.partition.liveFields]
    by_cases he : address=(SparseIntervalPool.allocate state.pool).handle
    · subst address
      constructor
      · intro _
        exact ⟨state.next,by simp [SparseIntervalPool.set]⟩
      · intro _; exact List.mem_cons_self
    · rw [List.mem_cons]
      simp only [he,false_or,SparseIntervalPool.set,ite_false]
      rw [←hm.reserved,hm.pool.partition.liveFields]
  · change 1≤state.next+1
    omega
  · intro logical physical hf
    change SparseIntervalPool.set state.forward state.next
      (some (SparseIntervalPool.allocate state.pool).handle) logical=some physical at hf
    change 1≤logical ∧ logical<state.next+1
    by_cases he : logical=state.next
    · subst logical
      exact ⟨hm.positive,by omega⟩
    · simp only [SparseIntervalPool.set,ite_eq_right he] at hf
      have hb := hm.logicalBounds logical physical hf
      exact ⟨hb.1,by omega⟩

theorem retained_not_allocated (state : State) (live starts : List Nat)
    (hm : Model state live starts) (physical logical : Nat) (hr : state.reverse physical=some logical) :
    physical≠(reserve state).2 := by
  intro he
  change physical=(SparseIntervalPool.allocate state.pool).handle at he
  rw [he,allocated_unbound state live starts hm] at hr
  cases hr

end DynamicLexBFS.SparseNameBindings
