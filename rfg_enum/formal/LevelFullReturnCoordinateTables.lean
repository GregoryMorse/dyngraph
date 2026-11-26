module
public import LevelFullReturnCoordinateQueries

@[expose] public section

/-! Complete FULL-T/FULL-Q paper G tables, exact sparse source entries,
and whole-table totals use every original finite key once. -/
namespace ReducibleFlow.Formal

def levelRefinedNativeFullReturnCoordinateTable (parentSize mu chi : Nat) (parentReturn : Bool) :
    List (LevelFiniteRefinedKey parentSize chi × Nat) :=
  (levelFiniteRefinedKeyExecutableListing parentSize chi).elements.map
    (fun key => (key, levelRefinedNativeFullReturnCoordinateCoefficient parentSize mu chi parentReturn key))

def levelRefinedNativeFullReturnCoordinateSparseTable (parentSize mu chi : Nat) (parentReturn : Bool) :
    List (LevelFiniteRefinedKey parentSize chi × Nat) :=
  (levelRefinedNativeFullReturnCoordinateTable parentSize mu chi parentReturn).filter (fun entry => decide (entry.2 ≠ 0))

def levelRefinedNativeFullReturnCoordinateTotal (parentSize mu chi : Nat) (parentReturn : Bool) : Nat :=
  ((levelRefinedNativeFullReturnCoordinateTable parentSize mu chi parentReturn).map Prod.snd).sum

theorem level_refined_native_full_return_coordinate_table_keys (parentSize mu chi : Nat) (parentReturn : Bool) :
    (levelRefinedNativeFullReturnCoordinateTable parentSize mu chi parentReturn).map Prod.fst =
      (levelFiniteRefinedKeyExecutableListing parentSize chi).elements := by
  simp only [levelRefinedNativeFullReturnCoordinateTable, List.map_map, Function.comp_def]
  exact List.map_id _

theorem level_refined_native_full_return_coordinate_table_key_nodup (parentSize mu chi : Nat) (parentReturn : Bool) :
    ((levelRefinedNativeFullReturnCoordinateTable parentSize mu chi parentReturn).map Prod.fst).Nodup := by
  rw [level_refined_native_full_return_coordinate_table_keys]
  exact (levelFiniteRefinedKeyExecutableListing parentSize chi).nodup

theorem level_refined_native_full_return_coordinate_sparse_key_nodup (parentSize mu chi : Nat) (parentReturn : Bool) :
    ((levelRefinedNativeFullReturnCoordinateSparseTable parentSize mu chi parentReturn).map Prod.fst).Nodup :=
  (level_refined_native_full_return_coordinate_table_key_nodup parentSize mu chi parentReturn).sublist
    (List.Sublist.map Prod.fst List.filter_sublist)

theorem level_refined_native_full_return_coordinate_table_entry (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) (value : Nat) :
    (key, value) ∈ levelRefinedNativeFullReturnCoordinateTable parentSize mu chi parentReturn ↔
      value = levelRefinedNativeFullReturnCoordinateCoefficient parentSize mu chi parentReturn key := by
  constructor
  · intro member
    obtain ⟨candidate, _, same⟩ := List.mem_map.mp member
    have keys := congrArg (fun entry : LevelFiniteRefinedKey parentSize chi × Nat => entry.1) same
    cases keys
    exact (congrArg (fun entry : LevelFiniteRefinedKey parentSize chi × Nat => entry.2) same).symm
  · intro same
    subst value
    exact List.mem_map.mpr ⟨key, (levelFiniteRefinedKeyExecutableListing parentSize chi).complete key, rfl⟩

theorem level_refined_native_full_return_coordinate_sparse_entry (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) (value : Nat) :
    (key, value) ∈ levelRefinedNativeFullReturnCoordinateSparseTable parentSize mu chi parentReturn ↔
      value = levelRefinedNativeFullReturnCoordinateCoefficient parentSize mu chi parentReturn key ∧ value ≠ 0 := by
  simp only [levelRefinedNativeFullReturnCoordinateSparseTable, List.mem_filter, decide_eq_true_eq,
    level_refined_native_full_return_coordinate_table_entry]

theorem level_refined_native_full_return_coordinate_sparse_weight (parentSize mu chi : Nat) (parentReturn : Bool) :
    ((levelRefinedNativeFullReturnCoordinateSparseTable parentSize mu chi parentReturn).map Prod.snd).sum =
      levelRefinedNativeFullReturnCoordinateTotal parentSize mu chi parentReturn :=
  level_named_table_zero_filter_weight_sum _

theorem level_refined_native_full_return_coordinate_total_invalid (parentSize mu chi : Nat) (parentReturn : Bool)
    (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeFullReturnCoordinateTotal parentSize mu chi parentReturn = 0 := by
  rw [levelRefinedNativeFullReturnCoordinateTotal, levelRefinedNativeFullReturnCoordinateTable, List.map_map]
  apply Eq.trans _ (sum_map_zero_weights (levelFiniteRefinedKeyExecutableListing parentSize chi).elements)
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact level_refined_native_full_return_coordinate_invalid parentSize mu chi parentReturn key invalid

theorem level_refined_native_full_return_coordinate_sparse_invalid (parentSize mu chi : Nat) (parentReturn : Bool)
    (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeFullReturnCoordinateSparseTable parentSize mu chi parentReturn = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨key, value⟩ member
  obtain ⟨counted, positive⟩ := (level_refined_native_full_return_coordinate_sparse_entry parentSize mu chi parentReturn key value).mp member
  rw [level_refined_native_full_return_coordinate_invalid parentSize mu chi parentReturn key invalid] at counted
  exact positive counted

universe u
variable {V : Type u}

abbrev LevelFullReturnCoordinateInputFiber (listing : FiniteListing V) (h : V) (seeds children : V → Prop) (ret : Option V)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :=
  {graph : LevelMarkedFlatGraph V h seeds ret //
    levelFiniteFullReturnCoordinateKey (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless) = key}

noncomputable def levelFullReturnCoordinateInputFiberListing (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (ret : Option V) (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    FiniteListing (LevelFullReturnCoordinateInputFiber listing h seeds children ret key) :=
  subtypeListing (levelMarkedFlatGraphListing listing h seeds ret) _

theorem level_full_return_coordinate_input_fiber_selection (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (ret : Option V) (graph : LevelMarkedFlatGraph V h seeds ret)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    levelFiniteFullReturnCoordinateKey (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless) = key ↔
      LevelFullReturnCoordinateInputSelection listing h children ret key graph :=
  (level_native_full_return_coordinate_key_check (listing.elements.length - 1) (selectionSize listing.elements children) key _).symm.trans
    (level_actual_native_full_return_coordinate_check listing h seeds children ret key graph)

noncomputable def levelFullReturnCoordinateInputFiberGetterLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (ret : Option V) (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    LabelIso (LevelFullReturnCoordinateInputFiber listing h seeds children ret key)
      {graph : LevelMarkedFlatGraph V h seeds ret // LevelFullReturnCoordinateInputSelection listing h children ret key graph} where
  forward := fun graph => ⟨graph.val, (level_full_return_coordinate_input_fiber_selection listing h seeds children ret graph.val key).mp graph.property⟩
  backward := fun graph => ⟨graph.val, (level_full_return_coordinate_input_fiber_selection listing h seeds children ret graph.val key).mpr graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem level_full_return_coordinate_input_fiber_native_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    finiteCardinality ⟨levelFullReturnCoordinateInputFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children ret key⟩ =
      levelRefinedNativeFullReturnCoordinateCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome key := by
  let labels := levelFullReturnCoordinateInputFiberGetterLabels listing h (fun vertex => marks vertex ∨ children vertex) children ret key
  have counted := cardinality_bijection
    ⟨levelFullReturnCoordinateInputFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children ret key⟩
    ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelFullReturnCoordinateInputSelection listing h children ret key)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (level_full_return_coordinate_input_native_count listing colors key)

noncomputable def levelFullReturnCoordinateInputCompleteLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (ret : Option V) :
    LabelIso (LevelMarkedFlatGraph V h seeds ret) (Sigma (LevelFullReturnCoordinateInputFiber listing h seeds children ret)) where
  forward := fun graph => ⟨levelFiniteFullReturnCoordinateKey
    (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless), ⟨graph, rfl⟩⟩
  backward := fun graph => graph.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨key, graph, same⟩
    cases same
    rfl

theorem level_full_return_coordinate_input_total_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret⟩ =
      levelRefinedNativeFullReturnCoordinateTotal (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome := by
  let keys := levelFiniteRefinedKeyExecutableListing (listing.elements.length - 1) (selectionSize listing.elements children)
  let fibers := levelFullReturnCoordinateInputFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children ret
  let labels := levelFullReturnCoordinateInputCompleteLabels listing h (fun vertex => marks vertex ∨ children vertex) children ret
  have counted := cardinality_bijection ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret⟩
    ⟨sigmaListing keys fibers⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have grouped := counted.trans (cardinality_sigma keys (fun key => ⟨fibers key⟩) ⟨sigmaListing keys fibers⟩)
  rw [levelRefinedNativeFullReturnCoordinateTotal, levelRefinedNativeFullReturnCoordinateTable, List.map_map]
  apply grouped.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact level_full_return_coordinate_input_fiber_native_count listing colors key

theorem level_full_return_coordinate_input_sparse_total_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret⟩ =
      ((levelRefinedNativeFullReturnCoordinateSparseTable (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome).map Prod.snd).sum := by
  rw [level_refined_native_full_return_coordinate_sparse_weight]
  exact level_full_return_coordinate_input_total_count listing colors

theorem level_full_return_coordinate_sparse_input_entry (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) (value : Nat) :
    (key, value) ∈ levelRefinedNativeFullReturnCoordinateSparseTable (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome ↔
        value = finiteCardinality ⟨subtypeListing
          (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
          (LevelFullReturnCoordinateInputSelection listing h children ret key)⟩ ∧ value ≠ 0 := by
  rw [level_refined_native_full_return_coordinate_sparse_entry, ← level_full_return_coordinate_input_native_count listing colors key]

theorem level_numeric_full_return_coordinate_totals_equal (parentSize mu chi : Nat) (parentReturn : Bool) :
    levelRefinedNativeFullReturnCoordinateTotal parentSize mu chi parentReturn = levelRefinedNativeTotal parentSize mu chi parentReturn := by
  by_cases guard : mu + chi + bitValue parentReturn ≤ parentSize
  · let listing := levelNumericInputListing parentSize mu chi parentReturn
    have counted := (level_full_return_coordinate_input_total_count listing (levelNumericInputColorSpec parentSize mu chi parentReturn)).symm.trans
      (level_marked_input_native_total_count listing (levelNumericInputColorSpec parentSize mu chi parentReturn))
    rw [level_numeric_input_parent_size parentSize mu chi parentReturn guard, level_numeric_input_mark_count,
      level_numeric_input_child_count, level_numeric_input_return_flag] at counted
    exact counted
  · rw [level_refined_native_full_return_coordinate_total_invalid parentSize mu chi parentReturn guard,
      level_refined_native_total_invalid parentSize mu chi parentReturn guard]

end ReducibleFlow.Formal

