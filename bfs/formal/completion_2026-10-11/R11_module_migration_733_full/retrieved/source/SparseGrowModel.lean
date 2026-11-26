module
public import SparseIntervalModel

@[expose] public section


set_option autoImplicit false

/-! The actual capacity-growth branch preserves the complete pool model.
It starts with no free intervals and reserves its one new address. -/
namespace DynamicLexBFS.SparseGrowModel
open SparseIntervalPool SparseIntervalModel

def grown (state : State) : State :=
  {state with capacity:=state.capacity+1,live:=set state.live (state.capacity+1) true}

theorem partition (state : State) (live : List Nat)
    (hm : SparseIntervalAccounting.Partition state live []) :
    SparseIntervalAccounting.Partition (grown state) ((state.capacity+1)::live) [] := by
  have hfresh : state.capacity+1∉live := by
    intro hk
    have hb := (hm.liveBounds _ hk).2
    omega
  refine ⟨List.nodup_cons.mpr ⟨hfresh,hm.liveNodup⟩,List.nodup_nil,?_,?_,?_,?_,?_,?_⟩
  · intro key
    by_cases he : key=state.capacity+1
    · subst key
      simp only [grown,set_same,List.mem_cons_self]
    · simpa only [grown,SparseIntervalPool.set,ite_eq_right he,List.mem_cons,he,false_or,ite_false] using hm.liveFields key
  · intro key
    exact hm.rangeFields key
  · intro key hk
    rcases List.mem_cons.mp hk with he | hmember
    · subst key
      change 1≤state.capacity+1 ∧ state.capacity+1≤state.capacity+1
      omega
    · have hb := hm.liveBounds key hmember
      change 1≤key ∧ key≤state.capacity+1
      omega
  · intro key hk
    exact False.elim (List.not_mem_nil hk)
  · intro key hk
    exact False.elim (List.not_mem_nil hk)
  · intro key hpositive hcapacity
    constructor
    · intro hfree
      by_cases he : key=state.capacity+1
      · subst key
        have ht : (grown state).live (state.capacity+1)=true := set_same _ _ _
        rw [ht] at hfree
        cases hfree
      · have hbound : key≤state.capacity := by
          change key≤state.capacity+1 at hcapacity
          omega
        have hold : state.live key=false := by
          simpa only [grown,SparseIntervalPool.set,ite_eq_right he] using hfree
        obtain ⟨start,hs,range,_,_,_⟩ := (hm.covers key hpositive hbound).mp hold
        exact False.elim (List.not_mem_nil hs)
    · rintro ⟨start,hs,range,_,_,_⟩
      exact False.elim (List.not_mem_nil hs)

theorem model (state : State) (live : List Nat) (hm : Model state live []) :
    Model (allocate state).state ((state.capacity+1)::live) [] := by
  have hh : state.first=0 := first_eq state [] hm.links
  have hg : (allocate state).state=grown state := by
    simp only [allocate,ite_eq_left hh,grown]
  rw [hg]
  exact ⟨partition state live hm.partition,hm.links,hm.endpoints⟩

end DynamicLexBFS.SparseGrowModel
