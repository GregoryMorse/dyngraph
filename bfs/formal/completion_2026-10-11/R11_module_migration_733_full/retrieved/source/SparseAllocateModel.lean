module
public import SparseGrowModel
public import SparseSingletonModel
public import SparseShortenModel
public import SparseCapacityStep

@[expose] public section


set_option autoImplicit false

/-! Every executed allocation branch preserves the full model. The
returned address is positive, fresh among reservations, and capacity
growth is bounded by the new reservation count. -/
namespace DynamicLexBFS.SparseAllocateModel
open SparseIntervalPool SparseIntervalModel

theorem model (state : State) (live starts : List Nat) (hm : Model state live starts) :
    ∃ nextStarts, Model (allocate state).state ((allocate state).handle::live) nextStarts := by
  cases starts with
  | nil =>
    have hh : state.first=0 := first_eq state [] hm.links
    have hv : (allocate state).handle=state.capacity+1 := by
      simp only [allocate,ite_eq_left hh]
    refine ⟨[],?_⟩
    rw [hv]
    exact SparseGrowModel.model state live hm
  | cons key post =>
    have hh : state.first=key := first_eq state (key::post) hm.links
    obtain ⟨range,hr,hpositive,hspan,_⟩ := hm.partition.rangeBounds key List.mem_cons_self
    have hz : key≠0 := by omega
    have hv : (allocate state).handle=key := by
      simp only [allocate,hh,ite_eq_right hz,hr]
    by_cases he : key=range.upper
    · refine ⟨post,?_⟩
      rw [hv]
      exact SparseSingletonModel.allocation state live post key range hm hr he.symm
    · have hw : key<range.upper := by omega
      refine ⟨(key+1)::post,?_⟩
      rw [hv]
      exact SparseShortenModel.allocation state live post key range hm hr hw

theorem fresh (state : State) (live starts : List Nat) (hm : Model state live starts) :
    1≤(allocate state).handle ∧ (allocate state).handle≤(allocate state).state.capacity ∧
      state.live (allocate state).handle=false ∧
      (allocate state).state.live (allocate state).handle=true := by
  obtain ⟨nextStarts,hnext⟩ := model state live starts hm
  have hb := hnext.partition.liveBounds (allocate state).handle List.mem_cons_self
  have hn := (List.nodup_cons.mp hnext.partition.liveNodup).1
  have hold : state.live (allocate state).handle=false := by
    cases he : state.live (allocate state).handle with
    | false => rfl
    | true => exact False.elim (hn ((hm.partition.liveFields _).mp he))
  exact ⟨hb.1,hb.2,hold,(hnext.partition.liveFields _).mpr List.mem_cons_self⟩

theorem correct_cost (state : State) (live starts : List Nat) (hm : Model state live starts) :
    (∃ nextStarts, Model (allocate state).state ((allocate state).handle::live) nextStarts) ∧
      (allocate state).operations.length≤18 ∧
      (allocate state).state.capacity≤max state.capacity (((allocate state).handle::live).length) := by
  exact ⟨model state live starts hm,allocate_charge state,
    SparseCapacityStep.allocation_capacity state live starts hm⟩

end DynamicLexBFS.SparseAllocateModel
