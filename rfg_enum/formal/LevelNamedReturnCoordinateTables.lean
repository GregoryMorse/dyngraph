module
public import LevelNamedReturnCoordinateInputKeys

@[expose] public section

/-! Complete and sparse executable paper M / tower M-hat tables count
EVERY original finite source graph once, with all invalid budgets retained. -/
namespace ReducibleFlow.Formal

def levelNativeNamedReturnCoordinateTable (parentSize mu chi : Nat) (parentReturn hardReturn : Bool) :
    List ((LevelChildDegreeWord parentSize chi × Fin (parentSize + 1)) × Nat) :=
  (levelReturnNativeNamedKeyListing parentSize chi).elements.map
    (fun key => (key, levelNativeNamedReturnCoordinateCoefficient parentSize mu chi parentReturn hardReturn key.1 key.2.val))

def levelNativeNamedReturnCoordinateSparseTable (parentSize mu chi : Nat) (parentReturn hardReturn : Bool) :
    List ((LevelChildDegreeWord parentSize chi × Fin (parentSize + 1)) × Nat) :=
  (levelNativeNamedReturnCoordinateTable parentSize mu chi parentReturn hardReturn).filter (fun entry => decide (entry.2 ≠ 0))

def levelNativeNamedReturnCoordinateTotal (parentSize mu chi : Nat) (parentReturn hardReturn : Bool) : Nat :=
  ((levelNativeNamedReturnCoordinateTable parentSize mu chi parentReturn hardReturn).map Prod.snd).sum

def levelPaperReturnNativeTable (vertices children marks : Nat) :
    List ((LevelChildDegreeWord vertices children × Fin (vertices + 1)) × Nat) :=
  levelNativeNamedReturnCoordinateTable vertices marks children true false

def levelTowerReturnNativeTable (vertices children marks : Nat) :
    List ((LevelChildDegreeWord vertices children × Fin (vertices + 1)) × Nat) :=
  levelNativeNamedReturnCoordinateTable vertices marks children true true

def levelPaperReturnNativeSparseTable (vertices children marks : Nat) :
    List ((LevelChildDegreeWord vertices children × Fin (vertices + 1)) × Nat) :=
  levelNativeNamedReturnCoordinateSparseTable vertices marks children true false

def levelTowerReturnNativeSparseTable (vertices children marks : Nat) :
    List ((LevelChildDegreeWord vertices children × Fin (vertices + 1)) × Nat) :=
  levelNativeNamedReturnCoordinateSparseTable vertices marks children true true

theorem level_native_named_return_coordinate_table_keys (parentSize mu chi : Nat) (parentReturn hardReturn : Bool) :
    (levelNativeNamedReturnCoordinateTable parentSize mu chi parentReturn hardReturn).map Prod.fst =
      (levelReturnNativeNamedKeyListing parentSize chi).elements := by
  simp only [levelNativeNamedReturnCoordinateTable, List.map_map, Function.comp_def]
  exact List.map_id _

theorem level_native_named_return_coordinate_table_key_nodup (parentSize mu chi : Nat) (parentReturn hardReturn : Bool) :
    ((levelNativeNamedReturnCoordinateTable parentSize mu chi parentReturn hardReturn).map Prod.fst).Nodup := by
  rw [level_native_named_return_coordinate_table_keys]
  exact (levelReturnNativeNamedKeyListing parentSize chi).nodup

theorem level_native_named_return_coordinate_sparse_key_nodup (parentSize mu chi : Nat) (parentReturn hardReturn : Bool) :
    ((levelNativeNamedReturnCoordinateSparseTable parentSize mu chi parentReturn hardReturn).map Prod.fst).Nodup :=
  (level_native_named_return_coordinate_table_key_nodup parentSize mu chi parentReturn hardReturn).sublist
    (List.Sublist.map Prod.fst List.filter_sublist)

theorem level_native_named_return_coordinate_table_entry (parentSize mu chi : Nat) (parentReturn hardReturn : Bool)
    (key : LevelChildDegreeWord parentSize chi × Fin (parentSize + 1)) (value : Nat) :
    (key, value) ∈ levelNativeNamedReturnCoordinateTable parentSize mu chi parentReturn hardReturn ↔
      value = levelNativeNamedReturnCoordinateCoefficient parentSize mu chi parentReturn hardReturn key.1 key.2.val := by
  constructor
  · intro member
    obtain ⟨candidate, _, same⟩ := List.mem_map.mp member
    have keys := congrArg (fun entry : (LevelChildDegreeWord parentSize chi × Fin (parentSize + 1)) × Nat => entry.1) same
    cases keys
    exact (congrArg (fun entry : (LevelChildDegreeWord parentSize chi × Fin (parentSize + 1)) × Nat => entry.2) same).symm
  · intro same
    subst value
    exact List.mem_map.mpr ⟨key, (levelReturnNativeNamedKeyListing parentSize chi).complete key, rfl⟩

theorem level_native_named_return_coordinate_sparse_entry (parentSize mu chi : Nat) (parentReturn hardReturn : Bool)
    (key : LevelChildDegreeWord parentSize chi × Fin (parentSize + 1)) (value : Nat) :
    (key, value) ∈ levelNativeNamedReturnCoordinateSparseTable parentSize mu chi parentReturn hardReturn ↔
      value = levelNativeNamedReturnCoordinateCoefficient parentSize mu chi parentReturn hardReturn key.1 key.2.val ∧ value ≠ 0 := by
  simp only [levelNativeNamedReturnCoordinateSparseTable, List.mem_filter, decide_eq_true_eq,
    level_native_named_return_coordinate_table_entry]

theorem level_native_named_return_coordinate_sparse_weight (parentSize mu chi : Nat) (parentReturn hardReturn : Bool) :
    ((levelNativeNamedReturnCoordinateSparseTable parentSize mu chi parentReturn hardReturn).map Prod.snd).sum =
      levelNativeNamedReturnCoordinateTotal parentSize mu chi parentReturn hardReturn :=
  level_named_table_zero_filter_weight_sum _

theorem level_native_named_return_coordinate_total_invalid (parentSize mu chi : Nat) (parentReturn hardReturn : Bool)
    (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelNativeNamedReturnCoordinateTotal parentSize mu chi parentReturn hardReturn = 0 := by
  rw [levelNativeNamedReturnCoordinateTotal, levelNativeNamedReturnCoordinateTable, List.map_map]
  apply Eq.trans _ (sum_map_zero_weights (levelReturnNativeNamedKeyListing parentSize chi).elements)
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact level_native_named_return_coordinate_invalid parentSize mu chi parentReturn hardReturn key.1 key.2.val invalid

theorem level_native_named_return_coordinate_sparse_invalid (parentSize mu chi : Nat) (parentReturn hardReturn : Bool)
    (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelNativeNamedReturnCoordinateSparseTable parentSize mu chi parentReturn hardReturn = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨key, value⟩ member
  obtain ⟨counted, positive⟩ := (level_native_named_return_coordinate_sparse_entry parentSize mu chi parentReturn hardReturn key value).mp member
  rw [level_native_named_return_coordinate_invalid parentSize mu chi parentReturn hardReturn key.1 key.2.val invalid] at counted
  exact positive counted

universe u
variable {V : Type u}

theorem level_named_return_coordinate_table_input_entry (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) (hardReturn : Bool)
    (key : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1))
    (value : Nat) :
    (key, value) ∈ levelNativeNamedReturnCoordinateTable (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome hardReturn ↔
        value = finiteCardinality ⟨subtypeListing
          (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
          (LevelNonReturnNamedChildInputSelection listing indexing ret hardReturn key.1 key.2.val)⟩ := by
  rw [level_native_named_return_coordinate_table_entry,
    ← level_named_return_coordinate_input_native_count listing colors indexing hardReturn key.1 key.2.val]

theorem level_named_return_coordinate_sparse_input_entry (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) (hardReturn : Bool)
    (key : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children) × Fin (listing.elements.length - 1 + 1))
    (value : Nat) :
    (key, value) ∈ levelNativeNamedReturnCoordinateSparseTable (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome hardReturn ↔
        value = finiteCardinality ⟨subtypeListing
          (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
          (LevelNonReturnNamedChildInputSelection listing indexing ret hardReturn key.1 key.2.val)⟩ ∧ value ≠ 0 := by
  rw [level_native_named_return_coordinate_sparse_entry,
    ← level_named_return_coordinate_input_native_count listing colors indexing hardReturn key.1 key.2.val]

theorem level_named_return_coordinate_input_total_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) (hardReturn : Bool) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret⟩ =
      levelNativeNamedReturnCoordinateTotal (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome hardReturn := by
  have grouped := level_named_return_coordinate_complete_source_sum listing h
    (fun vertex => marks vertex ∨ children vertex) children ret indexing hardReturn
  rw [levelNativeNamedReturnCoordinateTotal, levelNativeNamedReturnCoordinateTable, List.map_map]
  apply grouped.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact level_named_return_coordinate_fiber_native_count listing colors indexing hardReturn key

theorem level_named_return_coordinate_input_sparse_total_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) (hardReturn : Bool) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret⟩ =
      ((levelNativeNamedReturnCoordinateSparseTable (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome hardReturn).map Prod.snd).sum := by
  rw [level_native_named_return_coordinate_sparse_weight]
  exact level_named_return_coordinate_input_total_count listing colors indexing hardReturn

theorem level_named_return_coordinate_input_totals_equal (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) (hardReturn : Bool) :
    levelNativeNamedReturnCoordinateTotal (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome hardReturn =
        levelRefinedNativeTotal (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome :=
  (level_named_return_coordinate_input_total_count listing colors indexing hardReturn).symm.trans
    (level_marked_input_native_total_count listing colors)

theorem level_numeric_named_return_coordinate_totals_equal (parentSize mu chi : Nat) (parentReturn hardReturn : Bool) :
    levelNativeNamedReturnCoordinateTotal parentSize mu chi parentReturn hardReturn =
      levelRefinedNativeTotal parentSize mu chi parentReturn := by
  by_cases guard : mu + chi + bitValue parentReturn ≤ parentSize
  · let listing := levelNumericInputListing parentSize mu chi parentReturn
    let indexing := (finLabelIso (level_numeric_input_child_count parentSize mu chi parentReturn)).trans
      (levelCanonicalChildVertexLabels parentSize mu chi parentReturn)
    have counted := level_named_return_coordinate_input_totals_equal listing
      (levelNumericInputColorSpec parentSize mu chi parentReturn) indexing hardReturn
    rw [level_numeric_input_parent_size parentSize mu chi parentReturn guard, level_numeric_input_mark_count,
      level_numeric_input_child_count, level_numeric_input_return_flag] at counted
    exact counted
  · rw [level_native_named_return_coordinate_total_invalid parentSize mu chi parentReturn hardReturn guard,
      level_refined_native_total_invalid parentSize mu chi parentReturn guard]

end ReducibleFlow.Formal

