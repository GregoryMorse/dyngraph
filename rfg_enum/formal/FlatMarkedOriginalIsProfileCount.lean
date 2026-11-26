module
public import FlatMarkedActualReturnPartition
public import FlatMarkedLastConeOriginalGraphCount
public import StandaloneValidHeaderFMMIsShapeSequence

@[expose] public section

/-! The complete original physical-return profile listing, split into the
exhaustive disjoint canonical core and last-cone carriers, and joined to the
actual source-ordered Is shape traversal. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def flatMarkedOriginalIsProfileGraphListing {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (kg : List (Nat × Nat)) (c : Nat) :=
  subtypeListing (flatMarkedWholeProfileGraphListing vertices h x kg c)
    (fun graph => FlatMarkedPhysicalReturnClauses h r graph.val)

noncomputable def flatMarkedOriginalIsProfileObservation {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (kg : List (Nat × Nat)) (c : Nat) (observe : Nat → Int) : Int :=
  ((flatMarkedOriginalIsProfileGraphListing vertices h x r kg c).elements.map
    (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum

public theorem profileReturnPartition {V : Type u}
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

theorem flat_marked_original_Is_profile_WHOLE_disjoint_branch_weighted_count
    {V : Type u} (vertices : FiniteListing V) (h x r : V) (front : List (Nat × Nat)) (k g c : Nat)
    (positive : 0 < c) (different : r ≠ h) (notMark : r ≠ x) (observe : Nat → Int) :
    flatMarkedOriginalIsProfileObservation vertices h x r (front ++ [(k,g)]) c observe =
      ((flatMarkedOriginalReturnProfileGraphListing vertices h x r (front ++ [(k,g)]) c).elements.map
        (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum +
      ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c).elements.map
        (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum := by
  let base := flatMarkedWholeProfileGraphListing vertices h x (front ++ [(k,g)]) c
  let saved := fun graph : FlatMarkedWholeProfileGraph vertices h x (front ++ [(k,g)]) c =>
    FlatMarkedPhysicalReturnClauses h r graph.val
  let core := FlatMarkedCanonicalTerminalReturnProfile vertices h x r (front ++ [(k,g)]) c
  let last := FlatMarkedCanonicalLastConeReturnProfile vertices h x r front k g c
  let weight := fun graph : FlatMarkedWholeProfileGraph vertices h x (front ++ [(k,g)]) c =>
    observe (graphInDegree vertices graph.val.val r)
  change ((subtypeListing base saved).elements.map (fun graph => weight graph.val)).sum =
    ((subtypeListing base core).elements.map (fun graph => weight graph.val)).sum +
      ((subtypeListing base last).elements.map (fun graph => weight graph.val)).sum
  rw [weighted_subtype_sum_integer base saved weight,weighted_subtype_sum_integer base core weight,
    weighted_subtype_sum_integer base last weight,← sum_map_add_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph member
  have partition := profileReturnPartition vertices h x r front k g c positive different notMark graph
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

public theorem coreBranchAbsent {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (kg : List (Nat × Nat)) (c : Nat) (notCore : ¬ 2 ≤ c)
    (observe : Nat → Int) :
    ((flatMarkedOriginalReturnProfileGraphListing vertices h x r kg c).elements.map
      (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum = 0 := by
  have absent : ∀ graph : {graph : FlatMarkedWholeProfileGraph vertices h x kg c //
      FlatMarkedCanonicalTerminalReturnProfile vertices h x r kg c graph}, False := by
    intro graph
    exact notCore (flat_marked_actual_terminal_return_tag_forces_core_guard kg c vertices h r
      (flatMarkedWholeGraphToCode vertices h x kg c graph.val).val.1 graph.property.1)
  have empty : (flatMarkedOriginalReturnProfileGraphListing vertices h x r kg c).elements = [] := by
    cases eq : (flatMarkedOriginalReturnProfileGraphListing vertices h x r kg c).elements with
    | nil => rfl
    | cons graph rest => exact False.elim (absent graph)
  rw [empty]; rfl

public theorem lastBranchAbsent {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (front : List (Nat × Nat)) (k g c : Nat) (notInterior : ¬ 1 ≤ k)
    (observe : Nat → Int) :
    ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c).elements.map
      (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum = 0 := by
  have absent : ∀ graph : {graph : FlatMarkedWholeProfileGraph vertices h x (front ++ [(k,g)]) c //
      FlatMarkedCanonicalLastConeReturnProfile vertices h x r front k g c graph}, False := by
    intro graph
    exact notInterior (flat_marked_actual_last_cone_return_tag_forces_interior_guard front k g c vertices h r
      (flatMarkedWholeGraphToCode vertices h x (front ++ [(k,g)]) c graph.val).val.1 graph.property.1)
  have empty : (flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c).elements = [] := by
    cases eq : (flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c).elements with
    | nil => rfl
    | cons graph rest => exact False.elim (absent graph)
  rw [empty]; rfl

theorem flat_marked_original_Is_actual_shape_branches_WHOLE_profile_observation
    {V : Type} (vertices : FiniteListing V) (h x r : V) (shape : List (Nat × Nat) × Nat)
    (legal : FlatMarkedLiteralShape vertices.elements.length shape.1 shape.2)
    (different : r ≠ h) (notMark : r ≠ x) (observe : Nat → Int) :
    flatMarkedOriginalIsCoreShapeObservation vertices h x r shape observe +
      flatMarkedOriginalIsLastShapeObservation vertices h x r shape observe =
        flatMarkedOriginalIsProfileObservation vertices h x r shape.1 shape.2 observe := by
  rcases shape with ⟨kg,c⟩
  have core : flatMarkedOriginalIsCoreShapeObservation vertices h x r (kg,c) observe =
      ((flatMarkedOriginalReturnProfileGraphListing vertices h x r kg c).elements.map
        (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum := by
    unfold flatMarkedOriginalIsCoreShapeObservation
    by_cases guard : 2 ≤ c
    · rw [ite_eq_left guard]
    · rw [ite_eq_right guard,coreBranchAbsent vertices h x r kg c guard observe]
  rw [core]
  cases reversed : kg.reverse with
  | nil =>
    have empty : kg = [] := by
      have same := congrArg List.reverse reversed
      simpa only [List.reverse_reverse,List.reverse_nil] using same
    exact False.elim (legal.1 empty)
  | cons pair reversedFront =>
    rcases pair with ⟨k,g⟩
    have restored : kg = reversedFront.reverse ++ [(k,g)] := by
      have same := congrArg List.reverse reversed
      simpa only [List.reverse_reverse,List.reverse_cons] using same
    have last : flatMarkedOriginalIsLastShapeObservation vertices h x r (kg,c) observe =
        ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r reversedFront.reverse k g c).elements.map
          (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum := by
      simp only [flatMarkedOriginalIsLastShapeObservation,reversed]
      by_cases guard : 1 ≤ k
      · rw [ite_eq_left guard]
      · rw [ite_eq_right guard,lastBranchAbsent vertices h x r reversedFront.reverse k g c guard observe]
    rw [last,restored]
    exact (flat_marked_original_Is_profile_WHOLE_disjoint_branch_weighted_count
      vertices h x r reversedFront.reverse k g c legal.2.1 different notMark observe).symm

theorem standalone_valid_header_fmm_Is_actual_DEPTH_FIRST_WHOLE_profile_graph_models
    {Other V : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length = s+2)
    (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsBranchesQuery s table cache).1 observe =
      weightedTableObservation table observe +
        ((flatMarkedShapes (s+2)).map (fun shape =>
          flatMarkedOriginalIsProfileObservation vertices h x r shape.1 shape.2 observe)).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMIsBranchesQuery s table cache).2 := by
  have models := standalone_valid_header_fmm_Is_actual_DEPTH_FIRST_CORE_THEN_LAST_models
    s vertices size h x r hx hr xr table cache valid observe
  refine ⟨models.1.trans ?_,models.2⟩
  apply congrArg (fun value => weightedTableObservation table observe + value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro shape member
  exact flat_marked_original_Is_actual_shape_branches_WHOLE_profile_observation vertices h x r shape
    (by rw [size]; exact (flat_marked_shapes_mem_iff _ shape.1 shape.2).mp member)
    (Ne.symm hr) (Ne.symm xr) observe

public theorem profileIsDefaultRead (table : FiniteWeightedTable Nat) (q : Nat) :
    standaloneCfgDictionaryRead table q = (table.lookup q).getD 0 := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key,weight⟩
    by_cases same : key = q
    · subst key; simp [standaloneCfgDictionaryRead]
    · simp only [standaloneCfgDictionaryRead,ite_eq_right same,List.lookup_cons,
        beq_eq_false_iff_ne.mpr (Ne.symm same)]
      exact ih

public theorem profileIsIndicatorSum {A : Type} (items : List A) (P : A → Prop) [DecidablePred P] :
    (items.map (fun a => if P a then (1 : Int) else 0)).sum = (selectionSize items P : Int) := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    by_cases selected : P a <;> simp [selectionSize,selected,ih,Int.add_comm]

theorem standalone_valid_header_fmm_Is_WHOLE_profile_ALL_q_default0_getters
    {Other V : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length = s+2)
    (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (table : FiniteWeightedTable Nat) (unique : (table.map Prod.fst).Nodup)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (q : Nat) :
    ((standaloneValidHeaderFMMIsBranchesQuery s table cache).1.lookup q).getD 0 =
      (table.lookup q).getD 0 +
        ((flatMarkedShapes (s+2)).map (fun shape =>
          (selectionSize (flatMarkedOriginalIsProfileGraphListing vertices h x r shape.1 shape.2).elements
            (fun graph => graphInDegree vertices graph.val.val.val r = q) : Int))).sum := by
  have outputUnique := standalone_valid_header_fmm_Is_shapes_unique (s+2) (flatMarkedShapes (s+2)) table cache unique
  have counts := (standalone_valid_header_fmm_Is_actual_DEPTH_FIRST_WHOLE_profile_graph_models
    s vertices size h x r hx hr xr table cache valid (fun d => if d = q then 1 else 0)).1
  have old := standalone_cfg_dictionary_read_whole_lookup table unique q
  have updated := standalone_cfg_dictionary_read_whole_lookup
    (standaloneValidHeaderFMMIsBranchesQuery s table cache).1 outputUnique q
  rw [profileIsDefaultRead] at old updated
  rw [old,updated]
  refine counts.trans ?_
  apply congrArg (fun value => weightedTableLookup table q + value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro shape member
  exact profileIsIndicatorSum _ _

end ReducibleFlow.Formal

