module
public import SparseIntervalPool

@[expose] public section


set_option autoImplicit false

/-! A maximal partition into live handles and free intervals. Free-range
metadata is bounded by current live handles, even if the address capacity
reflects a much larger earlier state. Pool-operation preservation and the
pointer-program simulation are not established by these counting lemmas. -/
namespace DynamicLexBFS.SparseIntervalAccounting
open SparseIntervalPool

structure Partition (state : State) (live starts : List Nat) : Prop where
  liveNodup : live.Nodup
  startsNodup : starts.Nodup
  liveFields : ∀ key, state.live key=true ↔ key∈live
  rangeFields : ∀ key, (state.ranges key).isSome=true ↔ key∈starts
  liveBounds : ∀ key∈live, 1≤key ∧ key≤state.capacity
  rangeBounds : ∀ key∈starts, ∃ range, state.ranges key=some range ∧
    1≤key ∧ key≤range.upper ∧ range.upper≤state.capacity
  separation : ∀ left∈starts, ∀ right∈starts, ∀ lnode rnode,
    state.ranges left=some lnode → state.ranges right=some rnode →
    left<right → lnode.upper+1<right
  covers : ∀ key, 1≤key → key≤state.capacity →
    (state.live key=false ↔ ∃ start∈starts, ∃ range,
      state.ranges start=some range ∧ start≤key ∧ key≤range.upper)

theorem empty_partition : Partition empty [] [] := by
  refine ⟨List.nodup_nil,List.nodup_nil,?_,?_,?_,?_,?_,?_⟩
  · intro key; simp only [empty,Bool.false_eq_true,List.not_mem_nil]
  · intro key; simp only [empty,Option.isSome_none,Bool.false_eq_true,List.not_mem_nil]
  · intro key hk; exact False.elim (List.not_mem_nil hk)
  · intro key hk; exact False.elim (List.not_mem_nil hk)
  · intro left hl; exact False.elim (List.not_mem_nil hl)
  · intro key hp hm
    change key≤0 at hm
    omega

theorem predecessor_live (state : State) (live starts : List Nat)
    (hp : Partition state live starts) (start : Nat) (hs : start∈starts) :
    1≤start ∧ (start=1 ∨ state.live (start-1)=true) := by
  obtain ⟨node,hn,hpositive,hupper,hcapacity⟩ := hp.rangeBounds start hs
  refine ⟨hpositive,?_⟩
  by_cases hfirst : start=1
  · exact Or.inl hfirst
  · refine Or.inr ?_
    have hpred : 1≤start-1 := by omega
    have hbound : start-1≤state.capacity := by omega
    cases hf : state.live (start-1) with
    | true => rfl
    | false =>
      obtain ⟨other,ho,range,hr,hl,hu⟩ := (hp.covers (start-1) hpred hbound).mp hf
      have hless : other<start := by omega
      have hsep := hp.separation other ho start hs range node hr hn hless
      omega

theorem predecessor_nodup (starts : List Nat) (hn : starts.Nodup)
    (hp : ∀ start∈starts, 1≤start) : (starts.map (fun start => start-1)).Nodup := by
  induction starts with
  | nil => exact List.nodup_nil
  | cons start starts ih =>
    obtain ⟨hnot,hrest⟩ := List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨?_,ih hrest (fun key hk => hp key (List.mem_cons_of_mem start hk))⟩
    intro hm
    obtain ⟨other,ho,he⟩ := List.mem_map.mp hm
    change other-1=start-1 at he
    have hs := hp start (List.mem_cons_self)
    have ht := hp other (List.mem_cons_of_mem start ho)
    have heq : other=start := by omega
    exact hnot (heq ▸ ho)

theorem range_count (state : State) (live starts : List Nat)
    (hp : Partition state live starts) : starts.length≤live.length+1 := by
  have hn := predecessor_nodup starts hp.startsNodup
    (fun start hs => (predecessor_live state live starts hp start hs).1)
  have hsub : ∀ key∈starts.map (fun start => start-1), key∈0::live := by
    intro key hk
    obtain ⟨start,hs,rfl⟩ := List.mem_map.mp hk
    rcases (predecessor_live state live starts hp start hs).2 with hfirst | hprev
    · simp only [hfirst,Nat.sub_self,List.mem_cons_self]
    · exact List.mem_cons_of_mem 0 ((hp.liveFields (start-1)).mp hprev)
  have hc := hn.length_le_of_subset hsub
  simpa only [List.length_map,List.length_cons] using hc

theorem indexed_entry_bound (state : State) (live starts : List Nat)
    (hp : Partition state live starts) :
    live.length+2*starts.length≤3*live.length+2 := by
  have hc := range_count state live starts hp
  omega

end DynamicLexBFS.SparseIntervalAccounting
