module
public import StandaloneValidHeaderFMMMShapeCounts
public import FlatMarkedShapeIterator

@[expose] public section

/-! Complete actual depth-first M shape traversal and EVERY native table key.
The sum is over ALL source shapes and the proved original graph branch populations. -/
namespace ReducibleFlow.Formal
open Classical

def standaloneValidHeaderFMMMShapeItemQuery {Other : Type} (n : Nat) (shape : List (Nat × Nat) × Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  match shape.1 with
  | [] => (table,cache)
  | (k,g)::rest => standaloneValidHeaderFMMMShapeQuery n k g rest shape.2 table cache

noncomputable def flatMarkedMShapeTripleCount {V : Type} (vertices : FiniteListing V) (h x r : V)
    (shape : List (Nat × Nat) × Nat) (key : StandaloneValidHeaderFMMP2bMKey) : Int :=
  match shape.1 with
  | [] => 0
  | (k,g)::rest => flatMarkedMCoreShapeTripleCount vertices h x r k g rest shape.2 key+
      flatMarkedMLastShapeTripleCount vertices h x r k g rest shape.2 key

theorem standalone_valid_header_fmm_M_shape_item_WHOLE_original_models
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (shape : List (Nat × Nat) × Nat) (legal : FlatMarkedLiteralShape vertices.elements.length shape.1 shape.2)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    ((standaloneValidHeaderFMMMShapeItemQuery vertices.elements.length shape table cache).1.lookup key).getD 0 =
      (table.lookup key).getD 0+flatMarkedMShapeTripleCount vertices h x r shape key ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMMShapeItemQuery vertices.elements.length shape table cache).2 := by
  rcases shape with ⟨kg,c⟩
  cases kg with
  | nil => exact False.elim (legal.1 rfl)
  | cons first rest =>
    rcases first with ⟨k,g⟩
    have actual := standalone_valid_header_fmm_M_shape_WHOLE_original_ALL_triple_default0_counts
      vertices h x r hx hr xr k g rest c legal table unique cache valid key
    simpa only [standaloneValidHeaderFMMMShapeItemQuery,flatMarkedMShapeTripleCount,Int.add_assoc] using actual

theorem standalone_valid_header_fmm_M_shape_item_unique {Other : Type} (n : Nat) (shape : List (Nat × Nat) × Nat)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    (((standaloneValidHeaderFMMMShapeItemQuery n shape table cache).1).map Prod.fst).Nodup := by
  rcases shape with ⟨kg,c⟩
  cases kg with
  | nil => exact unique
  | cons first rest => exact standalone_valid_header_fmm_M_shape_query_unique n first.1 first.2 rest c table unique cache

def standaloneValidHeaderFMMMShapesQuery {Other : Type} (n : Nat) :
    List (List (Nat × Nat) × Nat) → FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey →
      StandaloneValidHeaderFMMSMSharedCache Other →
        FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other
  | [], table, cache => (table,cache)
  | shape::rest, table, cache =>
    let next := standaloneValidHeaderFMMMShapeItemQuery n shape table cache
    standaloneValidHeaderFMMMShapesQuery n rest next.1 next.2

theorem standalone_valid_header_fmm_M_shapes_unique {Other : Type} (n : Nat)
    (shapes : List (List (Nat × Nat) × Nat)) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (unique : (table.map Prod.fst).Nodup) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    (((standaloneValidHeaderFMMMShapesQuery n shapes table cache).1).map Prod.fst).Nodup := by
  induction shapes generalizing table cache with
  | nil => exact unique
  | cons shape rest ih => exact ih _ (standalone_valid_header_fmm_M_shape_item_unique n shape table unique cache) _

theorem standalone_valid_header_fmm_M_shapes_ordered_WHOLE_original_ALL_key_models
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (shapes : List (List (Nat × Nat) × Nat))
    (legal : ∀ shape ∈ shapes, FlatMarkedLiteralShape vertices.elements.length shape.1 shape.2)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey) (unique : (table.map Prod.fst).Nodup)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    ((standaloneValidHeaderFMMMShapesQuery vertices.elements.length shapes table cache).1.lookup key).getD 0 =
      (table.lookup key).getD 0+(shapes.map (fun shape => flatMarkedMShapeTripleCount vertices h x r shape key)).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMMShapesQuery vertices.elements.length shapes table cache).2 := by
  induction shapes generalizing table cache with
  | nil => simp only [standaloneValidHeaderFMMMShapesQuery,List.map_nil,List.sum_nil,Int.add_zero]; exact ⟨True.intro,valid⟩
  | cons shape rest ih =>
    have first := standalone_valid_header_fmm_M_shape_item_WHOLE_original_models
      vertices h x r hx hr xr shape (legal shape List.mem_cons_self) table unique cache valid key
    have firstUnique := standalone_valid_header_fmm_M_shape_item_unique vertices.elements.length shape table unique cache
    have later := ih (fun shape member => legal shape (List.mem_cons_of_mem _ member))
      (standaloneValidHeaderFMMMShapeItemQuery vertices.elements.length shape table cache).1 firstUnique
      (standaloneValidHeaderFMMMShapeItemQuery vertices.elements.length shape table cache).2 first.2
    refine ⟨later.1.trans ?_,later.2⟩
    rw [first.1]
    simp only [List.map_cons,List.sum_cons,Int.add_assoc]

def standaloneValidHeaderFMMMQuery {Other : Type} (s : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  standaloneValidHeaderFMMMShapesQuery (s+3) (flatMarkedShapeSourceRec (s+3) []) [] cache

theorem standalone_valid_header_fmm_M_actual_DEPTH_FIRST_WHOLE_original_ALL_default0_models
    {V Other : Type} (s : Nat) (vertices : FiniteListing V) (size : vertices.elements.length=s+3)
    (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (key : StandaloneValidHeaderFMMP2bMKey) :
    ((standaloneValidHeaderFMMMQuery s cache).1.lookup key).getD 0 =
      ((flatMarkedShapes (s+3)).map (fun shape => flatMarkedMShapeTripleCount vertices h x r shape key)).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMMQuery s cache).2 := by
  have actual := standalone_valid_header_fmm_M_shapes_ordered_WHOLE_original_ALL_key_models vertices h x r hx hr xr
    (flatMarkedShapes (s+3)) (fun shape member => by
      rw [size]
      exact (flat_marked_shapes_mem_iff _ shape.1 shape.2).mp member) [] List.nodup_nil cache valid key
  rw [size] at actual
  simpa only [standaloneValidHeaderFMMMQuery,flat_marked_shapes_source_port,List.lookup_nil,Option.getD_none,Int.zero_add] using actual

theorem standalone_valid_header_fmm_M_actual_DEPTH_FIRST_unique {Other : Type} (s : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    (((standaloneValidHeaderFMMMQuery s cache).1).map Prod.fst).Nodup :=
  standalone_valid_header_fmm_M_shapes_unique (s+3) (flatMarkedShapeSourceRec (s+3) []) [] List.nodup_nil cache

end ReducibleFlow.Formal

