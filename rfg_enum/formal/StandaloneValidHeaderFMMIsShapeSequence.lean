module
public import StandaloneValidHeaderFMMIsCoreShapes
public import StandaloneValidHeaderFMMIsLastRows

@[expose] public section

/-! Source-ordered Is traversal: guarded core branch, then guarded last-cone
branch, for every actual depth-first shape. The graph observations retain their
canonical return-location predicates; exhaustive return classification remains
an independent obligation. -/
namespace ReducibleFlow.Formal
open Classical

public theorem coreSMModels {Other V : Type}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (shape : List (Nat × Nat) × Nat) (legal : FlatMarkedLiteralShape vertices.elements.length shape.1 shape.2)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsCoreShapeQuery vertices.elements.length shape table cache).1 observe =
      weightedTableObservation table observe + flatMarkedOriginalIsCoreShapeObservation vertices h x r shape observe ∧
    StandaloneValidHeaderFMMSMCacheModels
      (standaloneValidHeaderFMMIsCoreShapeQuery vertices.elements.length shape table cache).2 := by
  have core := standalone_valid_header_fmm_Is_core_shape_actual_label_graph_models
    vertices h x r hx hr xr shape legal table cache valid.1 observe
  refine ⟨core.1,core.2,?_⟩
  intro n payload hit
  have unchanged := standalone_valid_header_fmm_Is_core_shapes_foreign_lookup
    vertices.elements.length [shape] table cache ("sm3",n)
    (by change "sm3" ≠ "d"; decide) (by change "sm3" ≠ "s"; decide) (by change "sm3" ≠ "m3"; decide)
  change (standaloneValidHeaderFMMIsCoreShapeQuery vertices.elements.length shape table cache).2.lookup ("sm3",n) = cache.lookup ("sm3",n) at unchanged
  rw [unchanged] at hit
  exact valid.2 n payload hit

public theorem coreShapeUnique {Other : Type} (n : Nat) (shape : List (Nat × Nat) × Nat)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMIsCoreShapeQuery n shape table cache).1.map Prod.fst).Nodup := by
  unfold standaloneValidHeaderFMMIsCoreShapeQuery
  split
  · exact standalone_valid_header_fmm_Is_core_rows_query_unique _ _ _ _ table unique _
  · exact unique

public def lastCoreQuery {Other : Type} (c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let state := standaloneValidHeaderFMMSharedProject cache
  let core := standaloneEverywhereFlatStrongQuery c state.dag
  (core.1.toNat,standaloneValidHeaderFMMCacheAssemble (core.2.map (fun entry => (entry.1.2,entry.2))) state.ssd
    (standaloneValidHeaderFMMCacheForeign cache))

public theorem lastCoreForeign {Other : Type} (c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat)
    (notD : key.1 ≠ "d") (notS : key.1 ≠ "s") :
    (lastCoreQuery c cache).2.lookup key = cache.lookup key := by
  rcases key with ⟨tag,n⟩
  unfold lastCoreQuery standaloneValidHeaderFMMCacheAssemble
  rw [List.lookup_append,List.lookup_append,standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_cache_encode_lookup,standalone_valid_header_fmm_cache_foreign_lookup]
  simp only [ite_eq_right notD,ite_eq_right notS,
    ite_eq_right (show ¬ (tag = "d" ∨ tag = "s") from fun hit => hit.elim notD notS),Option.none_or]

public theorem lastCoreModels {Other : Type} (c : Nat) (positive : 0 < c)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    (lastCoreQuery c cache).1 = FlatStrongNumber c ∧
    StandaloneValidHeaderFMMSMCacheModels (lastCoreQuery c cache).2 := by
  have core := standalone_everywhere_flat_strong_query_models c positive
    (standaloneValidHeaderFMMSharedProject cache).dag valid.1.1.1.1
  refine ⟨?_,standalone_valid_header_fmm_SSD_assemble_joint_models
    ⟨(standaloneEverywhereFlatStrongQuery c (standaloneValidHeaderFMMSharedProject cache).dag).2,
      (standaloneValidHeaderFMMSharedProject cache).ssd⟩ ⟨core.2,valid.1.1.1.2⟩ cache valid.1,?_⟩
  · change (standaloneEverywhereFlatStrongQuery c (standaloneValidHeaderFMMSharedProject cache).dag).1.toNat = _
    rw [core.1,Int.toNat_natCast]
  · intro n payload hit
    rw [lastCoreForeign c cache ("sm3",n) (by change "sm3" ≠ "d"; decide)
      (by change "sm3" ≠ "s"; decide)] at hit
    exact valid.2 n payload hit

def standaloneValidHeaderFMMIsLastShapeQuery {Other : Type} (n : Nat)
    (shape : List (Nat × Nat) × Nat) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  match shape.1.reverse with
  | [] => (table,cache)
  | (k,g) :: reversedFront =>
    if 1 ≤ k then
      let core := lastCoreQuery shape.2 cache
      standaloneValidHeaderFMMIsLastRowsQuery shape.1 shape.2 (1+k)
        ((flatMarkedLabelsNative (n-3) (flatMarkedLastConeLabelGroups reversedFront.reverse k g shape.2)).getD 0 * core.1) table core.2
    else (table,cache)

noncomputable def flatMarkedOriginalIsLastShapeObservation {V : Type}
    (vertices : FiniteListing V) (h x r : V) (shape : List (Nat × Nat) × Nat) (observe : Nat → Int) : Int :=
  match shape.1.reverse with
  | [] => 0
  | (k,g) :: reversedFront =>
    if 1 ≤ k then
      ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r reversedFront.reverse k g shape.2).elements.map
        (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum
    else 0

public theorem lastShapeModels {Other V : Type}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (shape : List (Nat × Nat) × Nat) (legal : FlatMarkedLiteralShape vertices.elements.length shape.1 shape.2)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsLastShapeQuery vertices.elements.length shape table cache).1 observe =
      weightedTableObservation table observe + flatMarkedOriginalIsLastShapeObservation vertices h x r shape observe ∧
    StandaloneValidHeaderFMMSMCacheModels
      (standaloneValidHeaderFMMIsLastShapeQuery vertices.elements.length shape table cache).2 := by
  rcases shape with ⟨kg,c⟩
  cases reversed : kg.reverse with
  | nil =>
    simp only [standaloneValidHeaderFMMIsLastShapeQuery,flatMarkedOriginalIsLastShapeObservation,reversed,Int.add_zero]
    exact ⟨True.intro,valid⟩
  | cons pair reversedFront =>
    rcases pair with ⟨k,g⟩
    have restored : kg = reversedFront.reverse ++ [(k,g)] := by
      have same := congrArg List.reverse reversed
      simpa only [List.reverse_reverse,List.reverse_cons] using same
    by_cases interior : 1 ≤ k
    · have core := lastCoreModels c legal.2.1 cache valid
      have rows := standalone_valid_header_fmm_Is_last_rows_query_WHOLE_graph_models
        vertices h x r hx hr xr reversedFront.reverse k g c interior (by simpa only [restored] using legal)
        table (lastCoreQuery c cache).2 core.2 observe
      simp only [standaloneValidHeaderFMMIsLastShapeQuery,flatMarkedOriginalIsLastShapeObservation,reversed,ite_eq_left interior]
      rw [core.1]
      simpa only [restored] using rows
    · simp only [standaloneValidHeaderFMMIsLastShapeQuery,flatMarkedOriginalIsLastShapeObservation,reversed,ite_eq_right interior,Int.add_zero]
      exact ⟨True.intro,valid⟩

public theorem lastShapeUnique {Other : Type} (n : Nat) (shape : List (Nat × Nat) × Nat)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMIsLastShapeQuery n shape table cache).1.map Prod.fst).Nodup := by
  unfold standaloneValidHeaderFMMIsLastShapeQuery
  split
  · exact unique
  · split
    · exact standalone_valid_header_fmm_Is_last_rows_unique _ _ _ table unique
    · exact unique

def standaloneValidHeaderFMMIsShapeQuery {Other : Type} (n : Nat)
    (shape : List (Nat × Nat) × Nat) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let core := standaloneValidHeaderFMMIsCoreShapeQuery n shape table cache
  standaloneValidHeaderFMMIsLastShapeQuery n shape core.1 core.2

theorem standalone_valid_header_fmm_Is_shape_CORE_THEN_LAST_graph_models
    {Other V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (shape : List (Nat × Nat) × Nat) (legal : FlatMarkedLiteralShape vertices.elements.length shape.1 shape.2)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsShapeQuery vertices.elements.length shape table cache).1 observe =
      weightedTableObservation table observe +
        (flatMarkedOriginalIsCoreShapeObservation vertices h x r shape observe +
          flatMarkedOriginalIsLastShapeObservation vertices h x r shape observe) ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMIsShapeQuery vertices.elements.length shape table cache).2 := by
  have core := coreSMModels vertices h x r hx hr xr shape legal table cache valid observe
  have last := lastShapeModels vertices h x r hx hr xr shape legal
    (standaloneValidHeaderFMMIsCoreShapeQuery vertices.elements.length shape table cache).1
    (standaloneValidHeaderFMMIsCoreShapeQuery vertices.elements.length shape table cache).2 core.2 observe
  refine ⟨last.1.trans ?_,last.2⟩
  rw [core.1,Int.add_assoc]

def standaloneValidHeaderFMMIsShapesQuery {Other : Type} (n : Nat) :
    List (List (Nat × Nat) × Nat) → FiniteWeightedTable Nat → StandaloneValidHeaderFMMSMSharedCache Other →
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other
  | [], table, cache => (table,cache)
  | shape :: rest, table, cache =>
    let next := standaloneValidHeaderFMMIsShapeQuery n shape table cache
    standaloneValidHeaderFMMIsShapesQuery n rest next.1 next.2

theorem standalone_valid_header_fmm_Is_shapes_ordered_WHOLE_branch_graph_models
    {Other V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (shapes : List (List (Nat × Nat) × Nat))
    (legal : ∀ shape ∈ shapes, FlatMarkedLiteralShape vertices.elements.length shape.1 shape.2)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsShapesQuery vertices.elements.length shapes table cache).1 observe =
      weightedTableObservation table observe +
        (shapes.map (fun shape => flatMarkedOriginalIsCoreShapeObservation vertices h x r shape observe +
          flatMarkedOriginalIsLastShapeObservation vertices h x r shape observe)).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMIsShapesQuery vertices.elements.length shapes table cache).2 := by
  induction shapes generalizing table cache with
  | nil =>
    simp only [standaloneValidHeaderFMMIsShapesQuery,List.map_nil,List.sum_nil,Int.add_zero]
    exact ⟨True.intro,valid⟩
  | cons shape rest ih =>
    have first := standalone_valid_header_fmm_Is_shape_CORE_THEN_LAST_graph_models
      vertices h x r hx hr xr shape (legal shape List.mem_cons_self) table cache valid observe
    have later := ih (fun shape member => legal shape (List.mem_cons_of_mem _ member))
      (standaloneValidHeaderFMMIsShapeQuery vertices.elements.length shape table cache).1
      (standaloneValidHeaderFMMIsShapeQuery vertices.elements.length shape table cache).2 first.2
    refine ⟨later.1.trans ?_,later.2⟩
    rw [first.1]
    simp only [List.map_cons,List.sum_cons,Int.add_assoc]

theorem standalone_valid_header_fmm_Is_shapes_unique {Other : Type} (n : Nat)
    (shapes : List (List (Nat × Nat) × Nat)) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMIsShapesQuery n shapes table cache).1.map Prod.fst).Nodup := by
  induction shapes generalizing table cache with
  | nil => exact unique
  | cons shape rest ih =>
    exact ih _ _ (lastShapeUnique n shape _ _ (coreShapeUnique n shape table cache unique))

def standaloneValidHeaderFMMIsBranchesQuery {Other : Type} (s : Nat)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  standaloneValidHeaderFMMIsShapesQuery (s+2) (flatMarkedShapes (s+2)) table cache

theorem standalone_valid_header_fmm_Is_actual_DEPTH_FIRST_CORE_THEN_LAST_models
    {Other V : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length = s+2)
    (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsBranchesQuery s table cache).1 observe =
      weightedTableObservation table observe +
        ((flatMarkedShapes (s+2)).map (fun shape => flatMarkedOriginalIsCoreShapeObservation vertices h x r shape observe +
          flatMarkedOriginalIsLastShapeObservation vertices h x r shape observe)).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMIsBranchesQuery s table cache).2 := by
  have models := standalone_valid_header_fmm_Is_shapes_ordered_WHOLE_branch_graph_models
    vertices h x r hx hr xr (flatMarkedShapes (s+2)) (fun shape member => by
      rw [size]; exact (flat_marked_shapes_mem_iff _ shape.1 shape.2).mp member) table cache valid observe
  rw [size] at models
  exact models

theorem standalone_valid_header_fmm_Is_shapes_foreign_lookup {Other : Type} (n : Nat)
    (shapes : List (List (Nat × Nat) × Nat)) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat)
    (notD : key.1 ≠ "d") (notS : key.1 ≠ "s") (notM : key.1 ≠ "m3") (notSM : key.1 ≠ "sm3") :
    (standaloneValidHeaderFMMIsShapesQuery n shapes table cache).2.lookup key = cache.lookup key := by
  induction shapes generalizing table cache with
  | nil => rfl
  | cons shape rest ih =>
    have core : (standaloneValidHeaderFMMIsCoreShapeQuery n shape table cache).2.lookup key = cache.lookup key := by
      exact standalone_valid_header_fmm_Is_core_shapes_foreign_lookup n [shape] table cache key notD notS notM
    have last : (standaloneValidHeaderFMMIsLastShapeQuery n shape
        (standaloneValidHeaderFMMIsCoreShapeQuery n shape table cache).1
        (standaloneValidHeaderFMMIsCoreShapeQuery n shape table cache).2).2.lookup key =
        (standaloneValidHeaderFMMIsCoreShapeQuery n shape table cache).2.lookup key := by
      unfold standaloneValidHeaderFMMIsLastShapeQuery
      split
      · rfl
      · split
        · exact (standalone_valid_header_fmm_Is_last_rows_query_foreign_lookup _ _ _ _ _ _ key notD notS notM notSM).trans
            (lastCoreForeign _ _ key notD notS)
        · rfl
    exact (ih _ _).trans (last.trans core)

end ReducibleFlow.Formal

