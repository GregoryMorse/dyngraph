module
public import FlatMarkedOriginalIsProfileCount
public import FlatMarkedWholeShapeSum

@[expose] public section

/-! Whole original marked physical-return family: BOTH shape extraction and
assembly inverses, complete shape-fiber weighted count, and actual Is native
query/cache/ALL default-zero degree selectors. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

abbrev FlatMarkedWholeIsGraph (V : Type u) (h x r : V) :=
  {graph : FlatMarkedWholeValidGraph V h x // FlatMarkedPhysicalReturnClauses h r graph.val}

abbrev FlatMarkedWholeIsShapeGraphs (vertices : FiniteListing V) (h x r : V) :=
  (shape : FlatMarkedLiteralShapeKey vertices.elements.length) ×
    {graph : FlatMarkedWholeProfileGraph vertices h x shape.val.1 shape.val.2 //
      FlatMarkedPhysicalReturnClauses h r graph.val}

noncomputable def flatMarkedWholeIsGraphListing (vertices : FiniteListing V) (h x r : V) :
    FiniteListing (FlatMarkedWholeIsGraph V h x r) :=
  subtypeListing (flatMarkedWholeValidGraphListing vertices h x)
    (fun graph => FlatMarkedPhysicalReturnClauses h r graph.val)

noncomputable def flatMarkedWholeIsShapeLabels (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (r : V) :
    LabelIso (FlatMarkedWholeIsGraph V h x r) (FlatMarkedWholeIsShapeGraphs vertices h x r) := by
  let coarse := flatMarkedWholeShapeGraphLabels vertices different
  let predicate := fun parts : FlatMarkedWholeShapeGraphs vertices h x =>
    FlatMarkedPhysicalReturnClauses h r parts.2.val
  let refined := markedSubtypeLabels coarse
    (fun graph => FlatMarkedPhysicalReturnClauses h r graph.val) predicate (fun graph => by
      have same := congrArg Subtype.val (coarse.left_inverse graph)
      change (coarse.forward graph).2.val = graph.val at same
      change FlatMarkedPhysicalReturnClauses h r (coarse.forward graph).2.val ↔ _
      rw [same])
  let regroup : LabelIso {parts : FlatMarkedWholeShapeGraphs vertices h x // predicate parts}
      (FlatMarkedWholeIsShapeGraphs vertices h x r) := {
    forward := fun parts => ⟨parts.val.1,⟨parts.val.2,parts.property⟩⟩
    backward := fun parts => ⟨⟨parts.1,parts.2.val⟩,parts.2.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  exact refined.trans regroup

theorem flat_marked_whole_Is_shape_labels_original_graph_preserved
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (r : V)
    (graph : FlatMarkedWholeIsGraph V h x r) :
    (flatMarkedWholeIsShapeLabels vertices different r).forward graph |>.2.val.val = graph.val.val := by
  exact congrArg Subtype.val
    ((flatMarkedWholeShapeGraphLabels vertices different).left_inverse graph.val)

theorem flat_marked_WHOLE_original_Is_graph_weighted_shape_sum
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (r : V) (observe : Nat → Int) :
    ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
      (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum =
      ((flatMarkedShapes vertices.elements.length).map (fun shape =>
        flatMarkedOriginalIsProfileObservation vertices h x r shape.1 shape.2 observe)).sum := by
  let shapes := flatMarkedLiteralShapeListing vertices.elements.length
  let rows := fun shape : FlatMarkedLiteralShapeKey vertices.elements.length =>
    flatMarkedOriginalIsProfileGraphListing vertices h x r shape.val.1 shape.val.2
  let labels := flatMarkedWholeIsShapeLabels vertices different r
  have moved := weighted_sum_relabel_integer (flatMarkedWholeIsGraphListing vertices h x r)
    (sigmaListing shapes rows) labels
    (fun graph => observe (graphInDegree vertices graph.val.val.val r))
    (fun parts => observe (graphInDegree vertices parts.2.val.val.val r)) (fun graph => by
      have same := flat_marked_whole_Is_shape_labels_original_graph_preserved vertices different r graph
      exact congrArg (fun original : FlatStrongGraph V h => observe (graphInDegree vertices original.val r)) same.symm)
  rw [moved,weighted_sigma_sum_integer]
  change (((flatMarkedShapes vertices.elements.length).attach.map _).map _).sum = _
  rw [List.map_map]
  change ((flatMarkedShapes vertices.elements.length).attach.map
    ((fun shape => flatMarkedOriginalIsProfileObservation vertices h x r shape.1 shape.2 observe) ∘ Subtype.val)).sum = _
  rw [← List.map_map,List.attach_map_subtype_val]

theorem standalone_valid_header_fmm_Is_WHOLE_original_graph_native_models
    {Other V : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length = s+2)
    (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsBranchesQuery s table cache).1 observe =
      weightedTableObservation table observe +
        ((flatMarkedWholeIsGraphListing vertices h x r).elements.map
          (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMIsBranchesQuery s table cache).2 := by
  have counted := standalone_valid_header_fmm_Is_actual_DEPTH_FIRST_WHOLE_profile_graph_models
    s vertices size h x r hx hr xr table cache valid observe
  have whole := flat_marked_WHOLE_original_Is_graph_weighted_shape_sum vertices hx r observe
  rw [size] at whole
  rw [← whole] at counted
  exact counted

public theorem wholeIsDefaultRead (table : FiniteWeightedTable Nat) (q : Nat) :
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

public theorem wholeIsIndicatorSum {A : Type} (items : List A) (P : A → Prop) [DecidablePred P] :
    (items.map (fun a => if P a then (1 : Int) else 0)).sum = (selectionSize items P : Int) := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    by_cases selected : P a <;> simp [selectionSize,selected,ih,Int.add_comm]

theorem standalone_valid_header_fmm_Is_WHOLE_original_ALL_q_native_default0_getters
    {Other V : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length = s+2)
    (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (table : FiniteWeightedTable Nat) (unique : (table.map Prod.fst).Nodup)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (q : Nat) :
    ((standaloneValidHeaderFMMIsBranchesQuery s table cache).1.lookup q).getD 0 =
      (table.lookup q).getD 0 +
        (selectionSize (flatMarkedWholeIsGraphListing vertices h x r).elements
          (fun graph => graphInDegree vertices graph.val.val.val r = q) : Int) := by
  have outputUnique := standalone_valid_header_fmm_Is_shapes_unique (s+2) (flatMarkedShapes (s+2)) table cache unique
  have counts := (standalone_valid_header_fmm_Is_WHOLE_original_graph_native_models
    s vertices size h x r hx hr xr table cache valid (fun d => if d = q then 1 else 0)).1
  have old := standalone_cfg_dictionary_read_whole_lookup table unique q
  have updated := standalone_cfg_dictionary_read_whole_lookup
    (standaloneValidHeaderFMMIsBranchesQuery s table cache).1 outputUnique q
  rw [wholeIsDefaultRead] at old updated
  rw [old,updated]
  exact counts.trans (congrArg (fun value => weightedTableLookup table q + value) (wholeIsIndicatorSum _ _))

theorem standalone_valid_header_fmm_Is_empty_table_WHOLE_literal_graph_count
    {Other V : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length = s+2)
    (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (q : Nat) :
    ((standaloneValidHeaderFMMIsBranchesQuery s [] cache).1.lookup q).getD 0 =
      (selectionSize (flatMarkedWholeIsGraphListing vertices h x r).elements
        (fun graph => graphInDegree vertices graph.val.val.val r = q) : Int) := by
  have exactCount := standalone_valid_header_fmm_Is_WHOLE_original_ALL_q_native_default0_getters
    s vertices size h x r hx hr xr [] (by simp only [List.map_nil,List.nodup_nil]) cache valid q
  simpa only [List.lookup_nil,Option.getD_none,Int.zero_add] using exactCount

end ReducibleFlow.Formal

