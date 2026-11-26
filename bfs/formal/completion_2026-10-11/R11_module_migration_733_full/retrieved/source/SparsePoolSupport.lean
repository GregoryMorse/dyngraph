module
public import SparseAllocatorSequence

@[expose] public section


set_option autoImplicit false

/-! Explicit finite supports cover every nondefault allocator table
entry. The lists are representation witnesses, never runtime scans.
Their lengths bound sparse dictionary storage by current reservations. -/
namespace DynamicLexBFS.SparsePoolSupport
open SparseIntervalPool SparseIntervalModel

def ranges (state : State) (starts : List Nat) : List (Nat × Range) :=
  starts.filterMap (fun key => (state.ranges key).map (fun range => (key,range)))

def ends (state : State) (starts : List Nat) : List (Nat × Nat) :=
  starts.filterMap (fun key => (state.ranges key).map (fun range => (range.upper,key)))

def bitmap (state : State) : List (Nat × Bool) :=
  (SparseReservationCount.reserved state).map (fun key => (key,true))

theorem range_lookup (state : State) (live starts : List Nat) (hm : Model state live starts)
    (key : Nat) (range : Range) : state.ranges key=some range ↔ (key,range)∈ranges state starts := by
  constructor
  · intro hr
    have hk : key∈starts := (hm.partition.rangeFields key).mp (by rw [hr]; rfl)
    apply List.mem_filterMap.mpr
    exact ⟨key,hk,by simp only [hr,Option.map_some]⟩
  · intro h
    obtain ⟨source,_,hp⟩ := List.mem_filterMap.mp h
    cases hr : state.ranges source with
    | none =>
      simp only [hr,Option.map_none] at hp
      cases hp
    | some node =>
      have hid : (source,node)=(key,range) := Option.some.inj
        (by simpa only [hr,Option.map_some] using hp)
      have hk : source=key := congrArg Prod.fst hid
      have hv : node=range := congrArg Prod.snd hid
      rw [←hk,←hv]
      exact hr

theorem end_lookup (state : State) (live starts : List Nat) (hm : Model state live starts)
    (upper start : Nat) : state.ends upper=some start ↔ (upper,start)∈ends state starts := by
  constructor
  · intro he
    obtain ⟨range,hs,hr,hu⟩ := (hm.endpoints upper start).mp he
    apply List.mem_filterMap.mpr
    exact ⟨start,hs,by simp only [hr,Option.map_some,hu]⟩
  · intro h
    obtain ⟨source,hs,hpair⟩ := List.mem_filterMap.mp h
    cases hr : state.ranges source with
    | none =>
      simp only [hr,Option.map_none] at hpair
      cases hpair
    | some range =>
      have hid : (range.upper,source)=(upper,start) := Option.some.inj
        (by simpa only [hr,Option.map_some] using hpair)
      have hu : range.upper=upper := congrArg Prod.fst hid
      have hsEq : source=start := congrArg Prod.snd hid
      apply (hm.endpoints upper start).mpr
      refine ⟨range,hsEq ▸ hs,?_,hu⟩
      rw [←hsEq]
      exact hr

theorem live_lookup (state : State) (live starts : List Nat) (hm : Model state live starts) (key : Nat) :
    state.live key=true ↔ (key,true)∈bitmap state := by
  constructor
  · intro ht
    apply List.mem_map.mpr
    exact ⟨key,(SparseReservationCount.member state live starts hm key).mpr
      ((hm.partition.liveFields key).mp ht),rfl⟩
  · intro hb
    obtain ⟨source,hs,he⟩ := List.mem_map.mp hb
    have hk : source=key := congrArg Prod.fst he
    apply (hm.partition.liveFields key).mpr
    exact hk ▸ ((SparseReservationCount.member state live starts hm source).mp hs)

theorem entry_bound (state : State) (live starts : List Nat) (hm : Model state live starts) :
    (bitmap state).length+(ranges state starts).length+(ends state starts).length≤
      3*SparseReservationCount.count state+2 := by
  have hr := List.length_filterMap_le (fun key => (state.ranges key).map (fun range => (key,range))) starts
  have he := List.length_filterMap_le (fun key => (state.ranges key).map (fun range => (range.upper,key))) starts
  have hs := SparseIntervalAccounting.range_count state live starts hm.partition
  have hc := SparseReservationCount.exact_count state live starts hm
  simp only [bitmap,List.length_map]
  change SparseReservationCount.count state+(ranges state starts).length+(ends state starts).length≤_
  change (ranges state starts).length≤starts.length at hr
  change (ends state starts).length≤starts.length at he
  omega

theorem range_word_bounds (state : State) (live starts : List Nat) (hm : Model state live starts)
    (key : Nat) (range : Range) (hr : state.ranges key=some range) :
    1≤key ∧ key≤range.upper ∧ range.upper≤state.capacity ∧
      range.previous≤state.capacity ∧ range.following≤state.capacity := by
  have hk : key∈starts := (hm.partition.rangeFields key).mp (by rw [hr]; rfl)
  obtain ⟨node,hnode,hpositive,hspan,hcapacity⟩ := hm.partition.rangeBounds key hk
  have hid : node=range := Option.some.inj (hnode.symm.trans hr)
  rw [hid] at hspan hcapacity
  have hlinks := range_links_bound state live starts hm key range hk hr
  exact ⟨hpositive,hspan,hcapacity,hlinks.1,hlinks.2⟩

theorem executed_entry_bound (ops : List SparseAllocatorSequence.Op) :
    ∃ live starts, Model (SparseAllocatorSequence.run empty ops) live starts ∧
      (bitmap (SparseAllocatorSequence.run empty ops)).length+
        (ranges (SparseAllocatorSequence.run empty ops) starts).length+
        (ends (SparseAllocatorSequence.run empty ops) starts).length≤
        3*SparseReservationCount.count (SparseAllocatorSequence.run empty ops)+2 := by
  obtain ⟨live,starts,hm⟩ := SparseAllocatorSequence.from_empty ops
  exact ⟨live,starts,hm,entry_bound _ _ _ hm⟩

end DynamicLexBFS.SparsePoolSupport
