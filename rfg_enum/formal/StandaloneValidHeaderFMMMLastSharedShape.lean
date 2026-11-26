module
public import FlatMarkedLastConeFirstDegreeOriginalCount
public import FlatMarkedActualReturnPartition

@[expose] public section

/-! Actual multi-shell M last branch: FlatStrong coefficient query BEFORE
reverse Y/cone loop and P2/T rows. The first-T table was queried by the outer shape. -/
namespace ReducibleFlow.Formal
open Classical

def standaloneValidHeaderFMMMLastCoreCoefficientQuery {Other : Type} (c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let state := standaloneValidHeaderFMMSharedProject cache
  let core := standaloneEverywhereFlatStrongQuery c state.dag
  (core.1.toNat,standaloneValidHeaderFMMCacheAssemble
    (core.2.map (fun entry => (entry.1.2,entry.2))) state.ssd (standaloneValidHeaderFMMCacheForeign cache))

theorem standalone_valid_header_fmm_M_last_core_coefficient_foreign_lookup {Other : Type} (c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat)
    (notD : key.1≠"d") (notS : key.1≠"s") :
    (standaloneValidHeaderFMMMLastCoreCoefficientQuery c cache).2.lookup key=cache.lookup key := by
  rcases key with ⟨tag,n⟩
  unfold standaloneValidHeaderFMMMLastCoreCoefficientQuery standaloneValidHeaderFMMCacheAssemble
  rw [List.lookup_append,List.lookup_append,standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_cache_encode_lookup,standalone_valid_header_fmm_cache_foreign_lookup]
  simp only [ite_eq_right notD,ite_eq_right notS,
    ite_eq_right (show ¬ (tag="d" ∨ tag="s") from fun hit => hit.elim notD notS),Option.none_or]

theorem standalone_valid_header_fmm_M_last_core_coefficient_models {Other : Type} (c : Nat) (positive : 0<c)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    (standaloneValidHeaderFMMMLastCoreCoefficientQuery c cache).1=FlatStrongNumber c ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMMLastCoreCoefficientQuery c cache).2 := by
  have core := standalone_everywhere_flat_strong_query_models c positive
    (standaloneValidHeaderFMMSharedProject cache).dag valid.1.1.1.1
  let state : StandaloneValidHeaderFMMSSDState :=
    ⟨(standaloneEverywhereFlatStrongQuery c (standaloneValidHeaderFMMSharedProject cache).dag).2,
      (standaloneValidHeaderFMMSharedProject cache).ssd⟩
  have stateValid : StandaloneValidHeaderFMMSSDCacheModels state := ⟨core.2,valid.1.1.1.2⟩
  refine ⟨?_,standalone_valid_header_fmm_SSD_assemble_joint_models state stateValid cache valid.1,?_⟩
  · change (standaloneEverywhereFlatStrongQuery c (standaloneValidHeaderFMMSharedProject cache).dag).1.toNat=_
    rw [core.1,Int.toNat_natCast]
  · intro n payload hit
    rw [standalone_valid_header_fmm_M_last_core_coefficient_foreign_lookup c cache ("sm3",n)
      (by change "sm3" ≠ "d"; decide) (by change "sm3" ≠ "s"; decide)] at hit
    exact valid.2 n payload hit

def standaloneValidHeaderFMMMLastSharedRowsQuery {Other : Type} (n a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  let core := standaloneValidHeaderFMMMLastCoreCoefficientQuery c cache
  let mult := (flatMarkedLabelsNative (n-3) (flatMarkedLastConeLabelGroups ((a,b)::rest) k g c)).getD 0 * core.1
  standaloneValidHeaderFMMMLastRowsQuery ((a,b)::(rest++[(k,g)])) c (1+k) mult cone table core.2

theorem standalone_valid_header_fmm_M_last_shared_rows_WHOLE_original_models
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (a b : Nat) (rest : List (Nat × Nat)) (k g c t : Nat) (interior : 1≤k)
    (shape : FlatMarkedLiteralShape vertices.elements.length (((a,b)::rest)++[(k,g)]) c)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (state : StandaloneValidHeaderFMMSSDState) (stateValid : StandaloneValidHeaderFMMSSDCacheModels state)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMLastSharedRowsQuery vertices.elements.length a b rest k g c
      (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1 table cache).1
      (fun key => if key.2.2=t then observe key.1 else 0) =
        weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0)+
          ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r ((a,b)::rest) k g c).elements.map
            (fun graph => if selectionSize vertices.elements (fun v => graph.val.val.val x v)=t then
              observe (graphInDegree vertices graph.val.val.val r) else 0)).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMMLastSharedRowsQuery vertices.elements.length a b rest k g c
      (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1 table cache).2 := by
  have core := standalone_valid_header_fmm_M_last_core_coefficient_models c shape.2.1 cache valid
  have rows := standalone_valid_header_fmm_M_last_rows_WHOLE_original_FIRST_degree_graph_models
    vertices h x r hx hr xr a b rest k g c t interior shape
    (standaloneValidHeaderFMMMLastCoreCoefficientQuery c cache).2 core.2 observe table state stateValid
  simp only [standaloneValidHeaderFMMMLastSharedRowsQuery]
  rw [core.1]
  exact rows

theorem standalone_valid_header_fmm_M_last_shared_rows_foreign_lookup {Other : Type}
    (n a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat)
    (notD : key.1≠"d") (notS : key.1≠"s") (notM : key.1≠"m3") (notSM : key.1≠"sm3") :
    (standaloneValidHeaderFMMMLastSharedRowsQuery n a b rest k g c cone table cache).2.lookup key=cache.lookup key := by
  exact (standalone_valid_header_fmm_M_last_prepared_foreign_lookup ((a,b)::(rest++[(k,g)])) c (1+k)
    (standaloneValidHeaderFMMMLastCoreCoefficientQuery c cache).2 key notD notS notM notSM).trans
    (standalone_valid_header_fmm_M_last_core_coefficient_foreign_lookup c cache key notD notS)

def standaloneValidHeaderFMMMLastSharedShapeQuery {Other : Type} (n a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey × StandaloneValidHeaderFMMSMSharedCache Other :=
  if 1≤k then standaloneValidHeaderFMMMLastSharedRowsQuery n a b rest k g c cone table cache else (table,cache)

theorem standalone_valid_header_fmm_M_last_shared_guarded_shape_WHOLE_original_models
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (a b : Nat) (rest : List (Nat × Nat)) (k g c t : Nat)
    (shape : FlatMarkedLiteralShape vertices.elements.length (((a,b)::rest)++[(k,g)]) c)
    (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (state : StandaloneValidHeaderFMMSSDState) (stateValid : StandaloneValidHeaderFMMSSDCacheModels state)
    (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMMLastSharedShapeQuery vertices.elements.length a b rest k g c
      (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1 table cache).1
      (fun key => if key.2.2=t then observe key.1 else 0) =
        weightedTableObservation table (fun key => if key.2.2=t then observe key.1 else 0)+
          ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r ((a,b)::rest) k g c).elements.map
            (fun graph => if selectionSize vertices.elements (fun v => graph.val.val.val x v)=t then
              observe (graphInDegree vertices graph.val.val.val r) else 0)).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMMLastSharedShapeQuery vertices.elements.length a b rest k g c
      (standaloneValidHeaderFMMConeDegreeQuery (1+a) state).1 table cache).2 := by
  by_cases interior : 1≤k
  · simpa only [standaloneValidHeaderFMMMLastSharedShapeQuery,ite_eq_left interior] using
      standalone_valid_header_fmm_M_last_shared_rows_WHOLE_original_models
        vertices h x r hx hr xr a b rest k g c t interior shape table cache valid state stateValid observe
  · have empty : (flatMarkedOriginalLastConeProfileGraphListing vertices h x r ((a,b)::rest) k g c).elements=[] := by
      cases eq : (flatMarkedOriginalLastConeProfileGraphListing vertices h x r ((a,b)::rest) k g c).elements with
      | nil => rfl
      | cons graph tail =>
        exact False.elim (interior (flat_marked_actual_last_cone_return_tag_forces_interior_guard ((a,b)::rest) k g c vertices h r
          (flatMarkedWholeGraphToCode vertices h x (((a,b)::rest)++[(k,g)]) c graph.val).val.1 graph.property.1))
    rw [empty]
    simp only [standaloneValidHeaderFMMMLastSharedShapeQuery,ite_eq_right interior,List.map_nil,List.sum_nil,Int.add_zero]
    exact ⟨True.intro,valid⟩

theorem standalone_valid_header_fmm_M_last_shared_guarded_shape_unique {Other : Type}
    (n a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (unique : (table.map Prod.fst).Nodup) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    (((standaloneValidHeaderFMMMLastSharedShapeQuery n a b rest k g c cone table cache).1).map Prod.fst).Nodup := by
  unfold standaloneValidHeaderFMMMLastSharedShapeQuery
  split
  · unfold standaloneValidHeaderFMMMLastSharedRowsQuery standaloneValidHeaderFMMMLastRowsQuery
    exact standalone_valid_header_fmm_M_last_rows_unique _ _ cone _ table unique
  · exact unique

theorem standalone_valid_header_fmm_M_last_shared_guarded_shape_foreign_lookup {Other : Type}
    (n a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat)
    (cone : FiniteWeightedTable Nat) (table : FiniteWeightedTable StandaloneValidHeaderFMMP2bMKey)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat)
    (notD : key.1≠"d") (notS : key.1≠"s") (notM : key.1≠"m3") (notSM : key.1≠"sm3") :
    (standaloneValidHeaderFMMMLastSharedShapeQuery n a b rest k g c cone table cache).2.lookup key=cache.lookup key := by
  unfold standaloneValidHeaderFMMMLastSharedShapeQuery
  split
  · exact standalone_valid_header_fmm_M_last_shared_rows_foreign_lookup n a b rest k g c cone table cache key notD notS notM notSM
  · rfl

end ReducibleFlow.Formal

