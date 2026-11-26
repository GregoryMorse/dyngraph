module
public import LevelReducedReturnInputBridges

@[expose] public section

/-! Complete reduced-return G tables and sparse interfaces count each
original source once. Conversion changes coordinates, retaining every weight. -/
namespace ReducibleFlow.Formal

def levelRefinedNativeReducedReturnTable (parentSize mu chi : Nat) (parentReturn : Bool) :
    List (LevelFiniteRefinedKey parentSize chi × Nat) :=
  (levelFiniteRefinedKeyExecutableListing parentSize chi).elements.map
    (fun key => (key, levelRefinedNativeReducedReturnCoefficient parentSize mu chi parentReturn key))

def levelRefinedNativeReducedReturnSparseTable (parentSize mu chi : Nat) (parentReturn : Bool) :
    List (LevelFiniteRefinedKey parentSize chi × Nat) :=
  (levelRefinedNativeReducedReturnTable parentSize mu chi parentReturn).filter (fun entry => decide (entry.2 ≠ 0))

def levelRefinedNativeReducedReturnTotal (parentSize mu chi : Nat) (parentReturn : Bool) : Nat :=
  ((levelRefinedNativeReducedReturnTable parentSize mu chi parentReturn).map Prod.snd).sum

theorem level_refined_native_reduced_return_table_keys (parentSize mu chi : Nat) (parentReturn : Bool) :
    (levelRefinedNativeReducedReturnTable parentSize mu chi parentReturn).map Prod.fst =
      (levelFiniteRefinedKeyExecutableListing parentSize chi).elements := by
  simp only [levelRefinedNativeReducedReturnTable, List.map_map, Function.comp_def]
  exact List.map_id _

theorem level_refined_native_reduced_return_table_key_nodup (parentSize mu chi : Nat) (parentReturn : Bool) :
    ((levelRefinedNativeReducedReturnTable parentSize mu chi parentReturn).map Prod.fst).Nodup := by
  rw [level_refined_native_reduced_return_table_keys]
  exact (levelFiniteRefinedKeyExecutableListing parentSize chi).nodup

theorem level_refined_native_reduced_return_sparse_key_nodup (parentSize mu chi : Nat) (parentReturn : Bool) :
    ((levelRefinedNativeReducedReturnSparseTable parentSize mu chi parentReturn).map Prod.fst).Nodup :=
  (level_refined_native_reduced_return_table_key_nodup parentSize mu chi parentReturn).sublist
    (List.Sublist.map Prod.fst List.filter_sublist)

theorem level_refined_native_reduced_return_table_entry (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) (value : Nat) :
    (key, value) ∈ levelRefinedNativeReducedReturnTable parentSize mu chi parentReturn ↔
      value = levelRefinedNativeReducedReturnCoefficient parentSize mu chi parentReturn key := by
  constructor
  · intro member
    obtain ⟨candidate, _, same⟩ := List.mem_map.mp member
    have keys := congrArg (fun entry : LevelFiniteRefinedKey parentSize chi × Nat => entry.1) same
    cases keys
    exact (congrArg (fun entry : LevelFiniteRefinedKey parentSize chi × Nat => entry.2) same).symm
  · intro same
    subst value
    exact List.mem_map.mpr ⟨key, (levelFiniteRefinedKeyExecutableListing parentSize chi).complete key, rfl⟩

theorem level_refined_native_reduced_return_sparse_entry (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) (value : Nat) :
    (key, value) ∈ levelRefinedNativeReducedReturnSparseTable parentSize mu chi parentReturn ↔
      value = levelRefinedNativeReducedReturnCoefficient parentSize mu chi parentReturn key ∧ value ≠ 0 := by
  simp only [levelRefinedNativeReducedReturnSparseTable, List.mem_filter, decide_eq_true_eq,
    level_refined_native_reduced_return_table_entry]

theorem level_refined_native_reduced_return_sparse_weight (parentSize mu chi : Nat) (parentReturn : Bool) :
    ((levelRefinedNativeReducedReturnSparseTable parentSize mu chi parentReturn).map Prod.snd).sum =
      levelRefinedNativeReducedReturnTotal parentSize mu chi parentReturn :=
  level_named_table_zero_filter_weight_sum _

theorem level_refined_native_reduced_return_invalid (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeReducedReturnCoefficient parentSize mu chi parentReturn key = 0 := by
  by_cases supported : LevelFiniteRefinedReducedReturnSupport key
  · rw [level_refined_native_reduced_return_supported _ _ _ _ _ supported]
    exact level_refined_native_coefficient_invalid parentSize mu chi parentReturn _ invalid
  · exact level_refined_native_reduced_return_unsupported _ _ _ _ _ supported

theorem level_refined_native_reduced_return_total_invalid (parentSize mu chi : Nat) (parentReturn : Bool)
    (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeReducedReturnTotal parentSize mu chi parentReturn = 0 := by
  rw [levelRefinedNativeReducedReturnTotal, levelRefinedNativeReducedReturnTable, List.map_map]
  apply Eq.trans _ (sum_map_zero_weights (levelFiniteRefinedKeyExecutableListing parentSize chi).elements)
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact level_refined_native_reduced_return_invalid parentSize mu chi parentReturn key invalid

theorem level_refined_native_reduced_return_sparse_invalid (parentSize mu chi : Nat) (parentReturn : Bool)
    (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeReducedReturnSparseTable parentSize mu chi parentReturn = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨key, value⟩ member
  obtain ⟨counted, positive⟩ := (level_refined_native_reduced_return_sparse_entry parentSize mu chi parentReturn key value).mp member
  rw [level_refined_native_reduced_return_invalid parentSize mu chi parentReturn key invalid] at counted
  exact positive counted

universe u
variable {V : Type u}

noncomputable def levelReducedReturnInputCompleteLabels (listing : FiniteListing V) (h : V) (seeds children : V → Prop)
    (ret : Option V) :
    LabelIso (LevelMarkedFlatGraph V h seeds ret) (Sigma (LevelReducedReturnInputFiber listing h seeds children ret)) where
  forward := fun graph => ⟨levelActualReducedReturnInputKey listing h children ret graph, ⟨graph, rfl⟩⟩
  backward := fun graph => graph.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    rintro ⟨key, graph, same⟩
    cases same
    rfl

theorem level_reduced_return_input_total_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret⟩ =
      levelRefinedNativeReducedReturnTotal (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome := by
  let keys := levelFiniteRefinedKeyExecutableListing (listing.elements.length - 1) (selectionSize listing.elements children)
  let fibers := levelReducedReturnInputFiberListing listing h (fun vertex => marks vertex ∨ children vertex) children ret
  let labels := levelReducedReturnInputCompleteLabels listing h (fun vertex => marks vertex ∨ children vertex) children ret
  have counted := cardinality_bijection ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret⟩
    ⟨sigmaListing keys fibers⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have grouped := counted.trans (cardinality_sigma keys (fun key => ⟨fibers key⟩) ⟨sigmaListing keys fibers⟩)
  rw [levelRefinedNativeReducedReturnTotal, levelRefinedNativeReducedReturnTable, List.map_map]
  apply grouped.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact level_reduced_return_input_fiber_native_count listing colors indexing key

theorem level_reduced_return_input_sparse_total_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex}) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret⟩ =
      ((levelRefinedNativeReducedReturnSparseTable (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome).map Prod.snd).sum := by
  rw [level_refined_native_reduced_return_sparse_weight]
  exact level_reduced_return_input_total_count listing colors indexing

theorem level_reduced_return_sparse_input_entry (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (key : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) (value : Nat) :
    (key, value) ∈ levelRefinedNativeReducedReturnSparseTable (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome ↔
        value = finiteCardinality ⟨subtypeListing
          (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
          (fun graph => LevelReducedReturnInputSelection listing h children ret key graph.val)⟩ ∧ value ≠ 0 := by
  rw [level_refined_native_reduced_return_sparse_entry, ← level_reduced_return_input_getter_native_count listing colors indexing key]

theorem level_numeric_reduced_return_totals_equal (parentSize mu chi : Nat) (parentReturn : Bool) :
    levelRefinedNativeReducedReturnTotal parentSize mu chi parentReturn = levelRefinedNativeTotal parentSize mu chi parentReturn := by
  by_cases guard : mu + chi + bitValue parentReturn ≤ parentSize
  · let listing := levelNumericInputListing parentSize mu chi parentReturn
    let indexing := (finLabelIso (level_numeric_input_child_count parentSize mu chi parentReturn)).trans
      (levelCanonicalChildVertexLabels parentSize mu chi parentReturn)
    have counted := (level_reduced_return_input_total_count listing (levelNumericInputColorSpec parentSize mu chi parentReturn) indexing).symm.trans
      (level_marked_input_native_total_count listing (levelNumericInputColorSpec parentSize mu chi parentReturn))
    rw [level_numeric_input_parent_size parentSize mu chi parentReturn guard, level_numeric_input_mark_count,
      level_numeric_input_child_count, level_numeric_input_return_flag] at counted
    exact counted
  · rw [level_refined_native_reduced_return_total_invalid parentSize mu chi parentReturn guard,
      level_refined_native_total_invalid parentSize mu chi parentReturn guard]

end ReducibleFlow.Formal

