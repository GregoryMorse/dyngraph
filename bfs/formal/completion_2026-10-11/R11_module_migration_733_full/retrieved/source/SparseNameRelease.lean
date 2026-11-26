module
public import SparseNameBindings

@[expose] public section


set_option autoImplicit false

/-! Removing the association for the released physical address preserves
the inverse annotation. Every remaining association stays reserved and
within capacity. This is a reservation proof; deciding when program
references may be dropped requires the program's liveness proof. -/
namespace DynamicLexBFS.SparseNameRelease
open SparseNameBindings

theorem clear_unbound (forward reverse : Association) (physical : Nat)
    (hi : Inverse forward reverse) (hp : reverse physical=none) :
    Inverse forward (SparseIntervalPool.set reverse physical none) := by
  intro logical address
  by_cases he : address=physical
  · subst address
    simpa only [SparseIntervalPool.set,ite_eq_left,hp] using hi logical physical
  · simpa only [SparseIntervalPool.set,ite_eq_right he] using hi logical address

theorem model (state : State) (live starts : List Nat) (physical : Nat)
    (hm : Model state live starts) :
    ∃ nextLive nextStarts,Model (release state physical) nextLive nextStarts ∧
      (∀ key,key∈nextLive ↔ key∈live ∧ key≠physical) ∧ nextLive.length≤live.length := by
  obtain ⟨nextLive,nextStarts,hpool,hmember,hsize⟩ :=
    SparseReleaseModel.model state.pool live starts physical hm.pool
  refine ⟨nextLive,nextStarts,⟨hpool,?_,?_,hm.positive,?_⟩,hmember,hsize⟩
  · change Inverse
      (match state.reverse physical with
      | none => state.forward
      | some logical => SparseIntervalPool.set state.forward logical none)
      (SparseIntervalPool.set state.reverse physical none)
    cases hr : state.reverse physical with
    | none =>
      exact clear_unbound _ _ physical hm.inverse hr
    | some logical =>
      exact clear_inverse _ _ logical physical hm.inverse hr
  · intro address
    change (SparseIntervalPool.release state.pool physical).1.live address=true ↔
      ∃ logical,SparseIntervalPool.set state.reverse physical none address=some logical
    rw [hpool.partition.liveFields,hmember]
    by_cases he : address=physical
    · subst address
      constructor
      · intro h; exact False.elim (h.2 rfl)
      · rintro ⟨logical,hr⟩
        simp only [SparseIntervalPool.set,ite_eq_left] at hr
        cases hr
    · constructor
      · intro h
        have ht := (hm.pool.partition.liveFields address).mpr h.1
        obtain ⟨logical,hr⟩ := (hm.reserved address).mp ht
        refine ⟨logical,?_⟩
        simpa only [SparseIntervalPool.set,ite_eq_right he] using hr
      · rintro ⟨logical,hr⟩
        have hold : state.reverse address=some logical := by
          simpa only [SparseIntervalPool.set,ite_eq_right he] using hr
        have ht := (hm.reserved address).mpr ⟨logical,hold⟩
        exact ⟨(hm.pool.partition.liveFields address).mp ht,he⟩
  · intro logical address hf
    change (match state.reverse physical with
      | none => state.forward
      | some name => SparseIntervalPool.set state.forward name none) logical=some address at hf
    change 1≤logical ∧ logical<state.next
    cases hr : state.reverse physical with
    | none =>
      simp only [hr] at hf
      exact hm.logicalBounds logical address hf
    | some name =>
      simp only [hr] at hf
      by_cases he : logical=name
      · subst logical
        simp only [SparseIntervalPool.set,ite_eq_left] at hf
        cases hf
      · have hold : state.forward logical=some address := by
          simpa only [SparseIntervalPool.set,ite_eq_right he] using hf
        exact hm.logicalBounds logical address hold

theorem physical_bounds (state : State) (live starts : List Nat) (hm : Model state live starts)
    (logical physical : Nat) (hf : state.forward logical=some physical) :
    1≤physical ∧ physical≤state.pool.capacity := by
  have hr := (hm.inverse logical physical).mp hf
  have ht := (hm.reserved physical).mpr ⟨logical,hr⟩
  exact hm.pool.partition.liveBounds physical ((hm.pool.partition.liveFields physical).mp ht)

theorem released_binding (state : State) (physical logical : Nat)
    (hr : state.reverse physical=some logical) :
    (release state physical).forward logical=none ∧
      (release state physical).reverse physical=none ∧
      (release state physical).next=state.next := by
  constructor
  · simp only [release,hr,SparseIntervalPool.set,ite_eq_left]
  · exact ⟨by simp only [release,SparseIntervalPool.set,ite_eq_left],rfl⟩

theorem reserve_mapping (state : State) :
    (reserve state).1.forward state.next=some (reserve state).2 ∧
      (reserve state).1.reverse (reserve state).2=some state.next := by
  constructor <;> simp only [reserve,SparseIntervalPool.set,ite_eq_left]

end DynamicLexBFS.SparseNameRelease
