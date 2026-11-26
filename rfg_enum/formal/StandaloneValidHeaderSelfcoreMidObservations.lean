module
public import StandaloneValidHeaderSelfcoreTableDispatch

@[expose] public section

/-! Arbitrary signed callbacks on actual mid/inner tables equal observations
of the WHOLE literal original graph populations; no key-prefix restriction. -/
namespace ReducibleFlow.Formal
open Classical

public theorem dictionaryLookup {K : Type} [DecidableEq K] (table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) (key : K) :
    weightedTableLookup table key = (table.lookup key).getD 0 := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨headKey, weight⟩
    have keys := List.nodup_cons.mp unique
    have later := ih keys.2
    change weight * (if headKey = key then 1 else 0) + weightedTableLookup tail key = _
    by_cases same : key = headKey
    · have absent : weightedTableLookup tail key = 0 := by
        have zero := List.map_congr_left (l := tail) (f := fun entry =>
          entry.2 * (if entry.1 = key then (1 : Int) else 0)) (g := fun _ => (0 : Int))
          (fun entry member => by
            have different : entry.1 ≠ key := by
              intro equal
              exact keys.1 (List.mem_map.mpr ⟨entry, member, equal.trans same⟩)
            rw [ite_eq_right different, Int.mul_zero])
        exact (congrArg List.sum zero).trans (sum_map_zero_integer tail)
      rw [absent]
      simp only [same, ite_true, Int.mul_one, Int.add_zero,
        List.lookup_cons, beq_self_eq_true, Option.getD_some]
    · simp only [ite_eq_right (Ne.symm same), Int.mul_zero, Int.zero_add,
        List.lookup_cons, beq_eq_false_iff_ne.mpr same]
      exact later


public theorem indicatorCount {A : Type} (listing : FiniteListing A) (P : A → Prop) :
    (listing.elements.map (fun a => if P a then (1:Int) else 0)).sum=
      (selectionSize listing.elements P : Int) := by
  have counted := finite_listing_indicator_count_integer listing P
  rw [cardinality_from_listing ⟨subtypeListing listing P⟩ (subtypeListing listing P),selection_size_listing] at counted
  exact counted

theorem standalone_valid_header_selfcore_M_table_WHOLE_weighted_callbacks
    {V : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length=s+3)
    (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (counted : StandaloneValidHeaderSelfcoreMTableModels s table)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    weightedTableObservation table observe=
      ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
        (fun graph => observe (flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r))).sum := by
  let histogram : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey :=
    (flatMarkedWholeIsGraphListing vertices h x r).elements.map
      (fun graph => (flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r,(1:Int)))
  have moved := weighted_table_lookup_observation_ext table histogram (fun key => by
    rw [dictionaryLookup table counted.1 key,counted.2 V vertices size h x r hx hr xr key]
    simp only [histogram,weightedTableLookup,weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]) observe
  exact moved.trans (by
    simp only [histogram,weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul])

theorem standalone_valid_header_selfcore_Is_table_WHOLE_weighted_callbacks
    {V : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length=s+2)
    (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (table : FiniteWeightedTable Nat) (counted : StandaloneValidHeaderSelfcoreIsTableModels s table)
    (observe : Nat → Int) :
    weightedTableObservation table observe=
      ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
        (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum := by
  let listing := flatMarkedWholeIsGraphListing vertices h x r
  let histogram : FiniteWeightedTable Nat := listing.elements.map
    (fun graph => (graphInDegree vertices graph.val.val.val r,(1:Int)))
  have moved := weighted_table_lookup_observation_ext table histogram (fun key => by
    rw [dictionaryLookup table counted.1 key,counted.2 V vertices size h x r hx hr xr key]
    have counts := indicatorCount listing (fun graph => graphInDegree vertices graph.val.val.val r=key)
    exact counts.symm.trans (by
      simp only [histogram,weightedTableLookup,weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]
      apply congrArg List.sum
      apply List.map_congr_left
      intro graph _
      by_cases same : graphInDegree vertices graph.val.val.val r=key <;> simp [same])) observe
  exact moved.trans (by
    simp only [histogram,listing,weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul])

theorem standalone_valid_header_selfcore_M_actual_memo_WHOLE_weighted_callbacks
    {V Other : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length=s+3)
    (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (validState : StandaloneValidHeaderSelfcoreAlphabetStateModels state)
    (validCache : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    ∃ table updatedState updatedCache,
      standaloneValidHeaderSelfcoreTableQuery "M" s state cache=some (Sum.inl table,updatedState,updatedCache) ∧
      weightedTableObservation table observe=
        ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
          (fun graph => observe (flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r))).sum ∧
      StandaloneValidHeaderSelfcoreAlphabetStateModels updatedState ∧ StandaloneValidHeaderFMMSMCacheModels updatedCache := by
  obtain ⟨value,newState,newCache,executed,counted,stateValid,cacheValid⟩ :=
    standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models "M" s (by simp) state cache validState validCache
  simp only [StandaloneValidHeaderSelfcoreAlphabetValueModels,show ("M":String)≠"A" from by decide,ite_false,ite_true] at counted
  obtain ⟨table,typed,counts⟩ := counted
  subst value
  exact ⟨table,newState,newCache,executed,
    standalone_valid_header_selfcore_M_table_WHOLE_weighted_callbacks s vertices size h x r hx hr xr table counts observe,
    stateValid,cacheValid⟩

theorem standalone_valid_header_selfcore_Is_actual_memo_WHOLE_weighted_callbacks
    {V Other : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length=s+2)
    (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (state : StandaloneValidHeaderSelfcoreAlphabetState) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (validState : StandaloneValidHeaderSelfcoreAlphabetStateModels state)
    (validCache : StandaloneValidHeaderFMMSMCacheModels cache) (observe : Nat → Int) :
    ∃ table updatedState updatedCache,
      standaloneValidHeaderSelfcoreTableQuery "Is" s state cache=some (Sum.inr (Sum.inl table),updatedState,updatedCache) ∧
      weightedTableObservation table observe=
        ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
          (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum ∧
      StandaloneValidHeaderSelfcoreAlphabetStateModels updatedState ∧ StandaloneValidHeaderFMMSMCacheModels updatedCache := by
  obtain ⟨value,newState,newCache,executed,counted,stateValid,cacheValid⟩ :=
    standalone_valid_header_selfcore_five_kind_actual_memo_count_cache_models "Is" s (by simp) state cache validState validCache
  simp only [StandaloneValidHeaderSelfcoreAlphabetValueModels,show ("Is":String)≠"A" from by decide,
    show ("Is":String)≠"M" from by decide,ite_false,ite_true] at counted
  obtain ⟨table,typed,counts⟩ := counted
  subst value
  exact ⟨table,newState,newCache,executed,
    standalone_valid_header_selfcore_Is_table_WHOLE_weighted_callbacks s vertices size h x r hx hr xr table counts observe,
    stateValid,cacheValid⟩

end ReducibleFlow.Formal

