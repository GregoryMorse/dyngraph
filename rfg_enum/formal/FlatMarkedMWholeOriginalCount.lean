module
public import FlatMarkedMCommonSourceKey
public import FlatMarkedWholeIsNativeCount

@[expose] public section

/-! Whole original M population: exhaustive physical-return branch partition,
complete shape regrouping, and the actual source-ordered query at every key. -/
namespace ReducibleFlow.Formal
universe u
open Classical

public theorem physicalProfilePartition {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (front : List (Nat × Nat)) (k g c : Nat)
    (positive : 0 < c) (different : r ≠ h) (notMark : r ≠ x)
    (graph : FlatMarkedWholeProfileGraph vertices h x (front ++ [(k,g)]) c) :
    FlatMarkedPhysicalReturnClauses h r graph.val ↔
      FlatMarkedCanonicalTerminalReturnProfile vertices h x r (front ++ [(k,g)]) c graph ∨
      FlatMarkedCanonicalLastConeReturnProfile vertices h x r front k g c graph := by
  constructor
  · intro saved
    have location := flat_marked_original_profile_saved_return_EXHAUSTIVE_native_guards
      vertices h x r (front ++ [(k,g)]) c positive different notMark graph saved
    rcases location with ⟨core,terminal⟩ | ⟨other,a,b,shape,interior,tagged⟩
    · exact Or.inl ⟨terminal,saved⟩
    · have lengths := congrArg List.length shape
      simp only [List.length_append,List.length_singleton] at lengths
      have same : other.length = front.length := by omega
      exact Or.inr ⟨by rw [same] at tagged; exact tagged,saved⟩
  · intro branch
    exact branch.elim (fun core => core.2) (fun last => last.2)

theorem flat_marked_original_return_profile_graph_weight_partition
    {V : Type u} (vertices : FiniteListing V) (h x r : V) (front : List (Nat × Nat)) (k g c : Nat)
    (positive : 0 < c) (different : r ≠ h) (notMark : r ≠ x) (weightGraph : FlatStrongGraph V h → Int) :
    ((flatMarkedOriginalIsProfileGraphListing vertices h x r (front ++ [(k,g)]) c).elements.map
      (fun graph => weightGraph graph.val.val)).sum =
      ((flatMarkedOriginalReturnProfileGraphListing vertices h x r (front ++ [(k,g)]) c).elements.map
        (fun graph => weightGraph graph.val.val)).sum +
      ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c).elements.map
        (fun graph => weightGraph graph.val.val)).sum := by
  let base := flatMarkedWholeProfileGraphListing vertices h x (front ++ [(k,g)]) c
  let saved := fun graph : FlatMarkedWholeProfileGraph vertices h x (front ++ [(k,g)]) c =>
    FlatMarkedPhysicalReturnClauses h r graph.val
  let core := FlatMarkedCanonicalTerminalReturnProfile vertices h x r (front ++ [(k,g)]) c
  let last := FlatMarkedCanonicalLastConeReturnProfile vertices h x r front k g c
  let weight := fun graph : FlatMarkedWholeProfileGraph vertices h x (front ++ [(k,g)]) c =>
    weightGraph graph.val
  change ((subtypeListing base saved).elements.map (fun graph => weight graph.val)).sum =
    ((subtypeListing base core).elements.map (fun graph => weight graph.val)).sum +
      ((subtypeListing base last).elements.map (fun graph => weight graph.val)).sum
  rw [weighted_subtype_sum_integer base saved weight,weighted_subtype_sum_integer base core weight,
    weighted_subtype_sum_integer base last weight,← sum_map_add_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph member
  have partition := physicalProfilePartition vertices h x r front k g c positive different notMark graph
  have disjoint : ¬ (FlatMarkedCanonicalTerminalReturnProfile vertices h x r (front ++ [(k,g)]) c graph ∧
      FlatMarkedCanonicalLastConeReturnProfile vertices h x r front k g c graph) := by
    rintro ⟨core,last⟩
    exact flat_marked_terminal_last_cone_return_tags_disjoint
      (flatMarkedWholeGraphToCode vertices h x (front ++ [(k,g)]) c graph).val.1.tag r front k g ⟨core.1,last.1⟩
  change (if FlatMarkedPhysicalReturnClauses h r graph.val then weight graph else 0) =
    (if FlatMarkedCanonicalTerminalReturnProfile vertices h x r (front ++ [(k,g)]) c graph then weight graph else 0) +
      (if FlatMarkedCanonicalLastConeReturnProfile vertices h x r front k g c graph then weight graph else 0)
  by_cases core : FlatMarkedCanonicalTerminalReturnProfile vertices h x r (front ++ [(k,g)]) c graph
  · have notLast : ¬ FlatMarkedCanonicalLastConeReturnProfile vertices h x r front k g c graph :=
      fun last => disjoint ⟨core,last⟩
    simp only [ite_eq_left core,ite_eq_right notLast,ite_eq_left (partition.mpr (Or.inl core)),Int.add_zero]
  · by_cases last : FlatMarkedCanonicalLastConeReturnProfile vertices h x r front k g c graph
    · simp only [ite_eq_right core,ite_eq_left last,ite_eq_left (partition.mpr (Or.inr last)),Int.zero_add]
    · have notSaved : ¬ FlatMarkedPhysicalReturnClauses h r graph.val :=
        fun saved => (partition.mp saved).elim core last
      simp only [ite_eq_right core,ite_eq_right last,ite_eq_right notSaved,Int.add_zero]

theorem flat_marked_WHOLE_original_return_graph_weighted_shape_sum
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (r : V) (weightGraph : FlatStrongGraph V h → Int) :
    ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
      (fun graph => weightGraph graph.val.val)).sum =
      ((flatMarkedShapes vertices.elements.length).map (fun shape =>
        ((flatMarkedOriginalIsProfileGraphListing vertices h x r shape.1 shape.2).elements.map
          (fun graph => weightGraph graph.val.val)).sum)).sum := by
  let shapes := flatMarkedLiteralShapeListing vertices.elements.length
  let rows := fun shape : FlatMarkedLiteralShapeKey vertices.elements.length =>
    flatMarkedOriginalIsProfileGraphListing vertices h x r shape.val.1 shape.val.2
  let labels := flatMarkedWholeIsShapeLabels vertices different r
  have moved := weighted_sum_relabel_integer (flatMarkedWholeIsGraphListing vertices h x r)
    (sigmaListing shapes rows) labels
    (fun graph => weightGraph graph.val.val)
    (fun parts => weightGraph parts.2.val.val) (fun graph => by
      have same := flat_marked_whole_Is_shape_labels_original_graph_preserved vertices different r graph
      exact congrArg (fun original : FlatStrongGraph V h => weightGraph original) same.symm)
  rw [moved,weighted_sigma_sum_integer]
  change (((flatMarkedShapes vertices.elements.length).attach.map _).map _).sum = _
  rw [List.map_map]
  change ((flatMarkedShapes vertices.elements.length).attach.map
    ((fun shape => ((flatMarkedOriginalIsProfileGraphListing vertices h x r shape.1 shape.2).elements.map
          (fun graph => weightGraph graph.val.val)).sum) ∘ Subtype.val)).sum = _
  rw [← List.map_map,List.attach_map_subtype_val]


theorem flat_marked_M_shape_count_WHOLE_original_profile_common_key
    {V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (shape : List (Nat × Nat) × Nat)
    (legal : FlatMarkedLiteralShape vertices.elements.length shape.1 shape.2)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    flatMarkedMShapeTripleCount vertices h x r shape key =
      ((flatMarkedOriginalIsProfileGraphListing vertices h x r shape.1 shape.2).elements.map
        (fun graph => if flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r=key then (1:Int) else 0)).sum := by
  rcases shape with ⟨kg,c⟩
  cases kg with
  | nil => exact False.elim (legal.1 rfl)
  | cons first rest =>
    rcases first with ⟨k,g⟩
    change flatMarkedMCoreShapeTripleCount vertices h x r k g rest c key+
      flatMarkedMLastShapeTripleCount vertices h x r k g rest c key = _
    rw [flat_marked_M_core_shape_count_common_physical_source_key vertices h x r hx hr xr,
      flat_marked_M_last_shape_count_common_physical_source_key vertices h x r hx hr xr k g rest c legal.2.1 key]
    let weight := fun graph : FlatStrongGraph V h =>
      if flatMarkedPhysicalMSourceKey vertices graph.val x r=key then (1:Int) else 0
    cases reversed : rest.reverse with
    | nil =>
      have empty : rest=[] := by
        have same := congrArg List.reverse reversed
        simpa only [List.reverse_reverse,List.reverse_nil] using same
      subst rest
      exact (flat_marked_original_return_profile_graph_weight_partition vertices h x r [] k g c
        legal.2.1 (Ne.symm hr) (Ne.symm xr) weight).symm
    | cons last reversedFront =>
      rcases last with ⟨lastK,lastG⟩
      have restored : rest=reversedFront.reverse++[(lastK,lastG)] := by
        have same := congrArg List.reverse reversed
        simpa only [List.reverse_reverse,List.reverse_cons] using same
      have partition := flat_marked_original_return_profile_graph_weight_partition vertices h x r
        ((k,g)::reversedFront.reverse) lastK lastG c legal.2.1 (Ne.symm hr) (Ne.symm xr) weight
      rw [restored]
      simpa only [List.cons_append] using partition.symm

theorem standalone_valid_header_fmm_M_WHOLE_original_graph_ALL_source_key_models
    {V Other : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length=s+3)
    (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    ((standaloneValidHeaderFMMMQuery s cache).1.lookup key).getD 0 =
      ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
        (fun graph => if flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r=key then (1:Int) else 0)).sum ∧
      StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMMQuery s cache).2 := by
  have actual := standalone_valid_header_fmm_M_actual_DEPTH_FIRST_WHOLE_original_ALL_default0_models
    s vertices size h x r hx hr xr cache valid key
  have whole := flat_marked_WHOLE_original_return_graph_weighted_shape_sum vertices hx r
    (fun graph => if flatMarkedPhysicalMSourceKey vertices graph.val x r=key then (1:Int) else 0)
  rw [size] at whole
  have branches : ((flatMarkedShapes (s+3)).map
      (fun shape => flatMarkedMShapeTripleCount vertices h x r shape key)).sum =
      ((flatMarkedShapes (s+3)).map (fun shape =>
        ((flatMarkedOriginalIsProfileGraphListing vertices h x r shape.1 shape.2).elements.map
          (fun graph => if flatMarkedPhysicalMSourceKey vertices graph.val.val.val x r=key then (1:Int) else 0)).sum)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro shape member
    exact flat_marked_M_shape_count_WHOLE_original_profile_common_key vertices h x r hx hr xr shape
      (by rw [size]; exact (flat_marked_shapes_mem_iff _ shape.1 shape.2).mp member) key
  exact ⟨actual.1.trans (branches.trans whole.symm),actual.2⟩

end ReducibleFlow.Formal

