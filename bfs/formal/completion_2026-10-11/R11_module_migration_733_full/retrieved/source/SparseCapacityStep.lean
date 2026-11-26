module
public import SparseIntervalModel

@[expose] public section


set_option autoImplicit false

/-! Capacity grows only when the represented free list is empty. At that
point every earlier address is reserved, so growth has a live-count bound.
This is a one-step theorem; sequence preservation is a further obligation. -/
namespace DynamicLexBFS.SparseCapacityStep
open SparseIntervalPool SparseIntervalModel

theorem empty_starts (state : State) (live starts : List Nat) (hm : Model state live starts)
    (hh : state.first=0) : starts=[] := by
  cases starts with
  | nil => rfl
  | cons key keys =>
    have hf : state.first=key := first_eq state (key::keys) hm.links
    obtain ⟨range,_,hp,_,_⟩ := hm.partition.rangeBounds key List.mem_cons_self
    omega

theorem full_live_count (state : State) (live starts : List Nat) (hm : Model state live starts)
    (hh : state.first=0) : state.capacity≤live.length := by
  have hs := empty_starts state live starts hm hh
  have hall : ∀ key∈List.range' 1 state.capacity, key∈live := by
    intro key hk
    obtain ⟨hpositive,hless⟩ := List.mem_range'_1.mp hk
    have hbound : key≤state.capacity := by omega
    apply (hm.partition.liveFields key).mp
    cases he : state.live key with
    | true => rfl
    | false =>
      obtain ⟨start,hstart,range,_,_,_⟩ := (hm.partition.covers key hpositive hbound).mp he
      rw [hs] at hstart
      exact False.elim (List.not_mem_nil hstart)
  have hn : (List.range' 1 state.capacity).Nodup := List.nodup_range'
  have hb := hn.length_le_of_subset hall
  simpa only [List.length_range'] using hb

theorem nongrowing (state : State) (hh : state.first≠0) :
    (allocate state).state.capacity=state.capacity := by
  cases hr : state.ranges state.first with
  | none => simp only [allocate,ite_eq_right hh,hr]
  | some range =>
    by_cases he : state.first=range.upper
    · simpa only [allocate,ite_eq_right hh,hr,ite_eq_left he] using
        (SparseIntervalViews.unlink_view state state.first range).1
    · simpa only [allocate,ite_eq_right hh,hr,ite_eq_right he] using
        (SparseIntervalViews.shift_view state state.first (state.first+1) range).1

theorem allocation_capacity (state : State) (live starts : List Nat) (hm : Model state live starts) :
    (allocate state).state.capacity≤max state.capacity (live.length+1) := by
  by_cases hh : state.first=0
  · have hb := full_live_count state live starts hm hh
    have hc : (allocate state).state.capacity=state.capacity+1 := by
      simp only [allocate,ite_eq_left hh]
    rw [hc]
    exact Nat.le_trans (Nat.add_le_add_right hb 1) (Nat.le_max_right _ _)
  · rw [nongrowing state hh]
    exact Nat.le_max_left _ _

end DynamicLexBFS.SparseCapacityStep
