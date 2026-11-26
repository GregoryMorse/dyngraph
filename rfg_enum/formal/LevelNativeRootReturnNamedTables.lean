module
public import LevelNativeRootReturnNamedCoefficients

@[expose] public section

/-! Complete genuinely executable named-key R and M tables, with exact
nonzero representations and universal return-key support. -/
namespace ReducibleFlow.Formal

def levelRootNativeDegreeWordListing (vertices children : Nat) :
    FiniteListing (Fin children → Fin (vertices - 1 + 1)) :=
  computablePiListing (finListing children) (fun _ => finListing (vertices - 1 + 1))
    (fun _ => ⟨0, Nat.zero_lt_succ (vertices - 1)⟩)

def levelReturnNativeNamedKeyListing (vertices children : Nat) :
    FiniteListing (LevelChildDegreeWord vertices children × Fin (vertices + 1)) :=
  productListing (levelChildDegreeWordListing vertices children) (finListing (vertices + 1))

def levelRootNativeTable (vertices children marks : Nat) : List ((Fin children → Fin (vertices - 1 + 1)) × Nat) :=
  (levelRootNativeDegreeWordListing vertices children).elements.map
    (fun degrees => (degrees, levelRootNativeTableCoefficient vertices children marks degrees))

def levelReturnNativeTable (vertices children marks : Nat) :
    List ((LevelChildDegreeWord vertices children × Fin (vertices + 1)) × Nat) :=
  (levelReturnNativeNamedKeyListing vertices children).elements.map
    (fun key => (key, levelReturnNativeTableCoefficient vertices children marks key.1 key.2.val))

def levelRootNativeSparseTable (vertices children marks : Nat) : List ((Fin children → Fin (vertices - 1 + 1)) × Nat) :=
  (levelRootNativeTable vertices children marks).filter (fun entry => decide (entry.2 ≠ 0))

def levelReturnNativeSparseTable (vertices children marks : Nat) :
    List ((LevelChildDegreeWord vertices children × Fin (vertices + 1)) × Nat) :=
  (levelReturnNativeTable vertices children marks).filter (fun entry => decide (entry.2 ≠ 0))

theorem level_root_native_table_keys (vertices children marks : Nat) :
    (levelRootNativeTable vertices children marks).map Prod.fst =
      (levelRootNativeDegreeWordListing vertices children).elements := by
  simp only [levelRootNativeTable, List.map_map, Function.comp_def]
  exact List.map_id _

theorem level_return_native_table_keys (vertices children marks : Nat) :
    (levelReturnNativeTable vertices children marks).map Prod.fst =
      (levelReturnNativeNamedKeyListing vertices children).elements := by
  simp only [levelReturnNativeTable, List.map_map, Function.comp_def]
  exact List.map_id _

theorem level_root_native_table_key_nodup (vertices children marks : Nat) :
    ((levelRootNativeTable vertices children marks).map Prod.fst).Nodup := by
  rw [level_root_native_table_keys]
  exact (levelRootNativeDegreeWordListing vertices children).nodup

theorem level_return_native_table_key_nodup (vertices children marks : Nat) :
    ((levelReturnNativeTable vertices children marks).map Prod.fst).Nodup := by
  rw [level_return_native_table_keys]
  exact (levelReturnNativeNamedKeyListing vertices children).nodup

theorem level_root_native_table_entry (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices - 1 + 1)) (value : Nat) :
    (degrees, value) ∈ levelRootNativeTable vertices children marks ↔
      value = levelRootNativeTableCoefficient vertices children marks degrees := by
  constructor
  · intro member
    obtain ⟨candidate, _, same⟩ := List.mem_map.mp member
    have keys := congrArg (fun entry : (Fin children → Fin (vertices - 1 + 1)) × Nat => entry.1) same
    cases keys
    exact (congrArg (fun entry : (Fin children → Fin (vertices - 1 + 1)) × Nat => entry.2) same).symm
  · intro same
    subst value
    exact List.mem_map.mpr ⟨degrees, (levelRootNativeDegreeWordListing vertices children).complete degrees, rfl⟩

theorem level_return_native_table_entry (vertices children marks : Nat)
    (key : LevelChildDegreeWord vertices children × Fin (vertices + 1)) (value : Nat) :
    (key, value) ∈ levelReturnNativeTable vertices children marks ↔
      value = levelReturnNativeTableCoefficient vertices children marks key.1 key.2.val := by
  constructor
  · intro member
    obtain ⟨candidate, _, same⟩ := List.mem_map.mp member
    have keys := congrArg (fun entry : (LevelChildDegreeWord vertices children × Fin (vertices + 1)) × Nat => entry.1) same
    cases keys
    exact (congrArg (fun entry : (LevelChildDegreeWord vertices children × Fin (vertices + 1)) × Nat => entry.2) same).symm
  · intro same
    subst value
    exact List.mem_map.mpr ⟨key, (levelReturnNativeNamedKeyListing vertices children).complete key, rfl⟩

theorem level_root_native_sparse_entry (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices - 1 + 1)) (value : Nat) :
    (degrees, value) ∈ levelRootNativeSparseTable vertices children marks ↔
      value = levelRootNativeTableCoefficient vertices children marks degrees ∧ value ≠ 0 := by
  simp only [levelRootNativeSparseTable, List.mem_filter, decide_eq_true_eq, level_root_native_table_entry]

theorem level_return_native_sparse_entry (vertices children marks : Nat)
    (key : LevelChildDegreeWord vertices children × Fin (vertices + 1)) (value : Nat) :
    (key, value) ∈ levelReturnNativeSparseTable vertices children marks ↔
      value = levelReturnNativeTableCoefficient vertices children marks key.1 key.2.val ∧ value ≠ 0 := by
  simp only [levelReturnNativeSparseTable, List.mem_filter, decide_eq_true_eq, level_return_native_table_entry]

theorem level_root_native_table_original_entry (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices - 1 + 1)) (value : Nat)
    (nonempty : vertices ≠ 0) (guard : marks + children ≤ vertices - 1) :
    (degrees, value) ∈ levelRootNativeTable vertices children marks ↔
      value = finiteCardinality ⟨subtypeListing
        (levelMarkedFlatGraphListing (levelNumericInputListing (vertices - 1) marks children false)
          (levelNumericInputEntry (vertices - 1) marks children false)
          (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
          (levelNumericInputReturn (vertices - 1) marks children false))
        (LevelCanonicalRootChildDegreeSelection (vertices - 1) marks children degrees)⟩ := by
  rw [level_root_native_table_entry, ← level_root_native_named_source_count vertices children marks degrees nonempty guard]

theorem level_return_native_table_original_entry (vertices children marks : Nat)
    (key : LevelChildDegreeWord vertices children × Fin (vertices + 1)) (value : Nat) (guard : marks + children + 1 ≤ vertices) :
    (key, value) ∈ levelReturnNativeTable vertices children marks ↔
      value = finiteCardinality ⟨subtypeListing
        (levelMarkedFlatGraphListing (levelNumericInputListing vertices marks children true)
          (levelNumericInputEntry vertices marks children true)
          (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
          (levelNumericInputReturn vertices marks children true))
        (LevelCanonicalNamedChildSelection vertices marks children true key.1 key.2.val)⟩ := by
  rw [level_return_native_table_entry, ← level_return_native_named_source_count vertices children marks key.1 key.2.val guard]

theorem level_root_native_sparse_original_entry (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices - 1 + 1)) (value : Nat)
    (nonempty : vertices ≠ 0) (guard : marks + children ≤ vertices - 1) :
    (degrees, value) ∈ levelRootNativeSparseTable vertices children marks ↔
      value = finiteCardinality ⟨subtypeListing
        (levelMarkedFlatGraphListing (levelNumericInputListing (vertices - 1) marks children false)
          (levelNumericInputEntry (vertices - 1) marks children false)
          (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
          (levelNumericInputReturn (vertices - 1) marks children false))
        (LevelCanonicalRootChildDegreeSelection (vertices - 1) marks children degrees)⟩ ∧ value ≠ 0 := by
  rw [level_root_native_sparse_entry, ← level_root_native_named_source_count vertices children marks degrees nonempty guard]

theorem level_return_native_sparse_original_entry (vertices children marks : Nat)
    (key : LevelChildDegreeWord vertices children × Fin (vertices + 1)) (value : Nat) (guard : marks + children + 1 ≤ vertices) :
    (key, value) ∈ levelReturnNativeSparseTable vertices children marks ↔
      value = finiteCardinality ⟨subtypeListing
        (levelMarkedFlatGraphListing (levelNumericInputListing vertices marks children true)
          (levelNumericInputEntry vertices marks children true)
          (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
          (levelNumericInputReturn vertices marks children true))
        (LevelCanonicalNamedChildSelection vertices marks children true key.1 key.2.val)⟩ ∧ value ≠ 0 := by
  rw [level_return_native_sparse_entry, ← level_return_native_named_source_count vertices children marks key.1 key.2.val guard]

theorem level_refined_native_named_child_return_outside (parentSize mu chi : Nat) (parentReturn : Bool)
    (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) (outside : parentSize < returnIn) :
    levelRefinedNativeNamedChildCoefficient parentSize mu chi parentReturn word returnIn = 0 := by
  by_cases guard : mu + chi + bitValue parentReturn ≤ parentSize
  · rw [← level_native_named_child_source_count parentSize mu chi parentReturn guard word returnIn]
    apply cardinality_empty
    intro graph
    have bound := level_loopless_return_indegree_bound (levelNumericInputListing parentSize mu chi parentReturn)
      graph.val.val graph.val.property.loopless (levelNumericInputReturn parentSize mu chi parentReturn)
    rw [level_numeric_input_parent_size parentSize mu chi parentReturn guard, graph.property.2] at bound
    omega
  · exact level_refined_native_named_child_invalid parentSize mu chi parentReturn word returnIn guard

end ReducibleFlow.Formal

