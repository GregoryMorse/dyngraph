module
public import FlatMarkedOriginalReturnProfileGraphs

@[expose] public section

/-! One actual heterogeneous d/s/m3 dictionary, with cross-namespace model
preservation. This is a mathematical cache port, not interpreter certification. -/
namespace ReducibleFlow.Formal
universe u
open Classical

def StandaloneValidHeaderFMMJointCacheModels {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) : Prop :=
  StandaloneValidHeaderFMMSharedCacheModels cache ∧ StandaloneValidHeaderFMMSharedM3Models cache

public theorem jointMarkedForeignSView {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMCacheView "s" (standaloneValidHeaderFMMMarkedForeign cache) =
      standaloneValidHeaderFMMCacheView "s" cache := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨⟨tag,n⟩,payload⟩
    simp only [standaloneValidHeaderFMMMarkedForeign] at ih
    by_cases d : tag = "d"
    · subst tag; cases payload <;> simp [standaloneValidHeaderFMMMarkedForeign, standaloneValidHeaderFMMCacheView, ih]
    · by_cases m : tag = "m3"
      · subst tag; cases payload <;> simp [standaloneValidHeaderFMMMarkedForeign, standaloneValidHeaderFMMCacheView, ih]
      · cases payload <;> simp [standaloneValidHeaderFMMMarkedForeign, standaloneValidHeaderFMMCacheView, d, m, ih]

public theorem jointMarkedAssembleSView {Other : Type u}
    (dag : List (Nat × StandaloneEverywhereDAGTable)) (marked : List (Nat × StandaloneValidHeaderFMMMarkedTable))
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMCacheView "s"
      (standaloneValidHeaderFMMMarkedAssemble dag marked (standaloneValidHeaderFMMMarkedForeign cache)) =
      standaloneValidHeaderFMMCacheView "s" cache := by
  have absent : standaloneValidHeaderFMMCacheView "s" (standaloneValidHeaderFMMMarkedEncode (Other := Other) marked) = [] := by
    induction marked with
    | nil => rfl
    | cons entry rest ih =>
      simp only [standaloneValidHeaderFMMMarkedEncode] at ih
      simp [standaloneValidHeaderFMMMarkedEncode, standaloneValidHeaderFMMCacheView, ih]
  simp only [standaloneValidHeaderFMMMarkedAssemble, standalone_valid_header_fmm_cache_view_append,
    standalone_valid_header_fmm_cache_view_encode, absent]
  exact jointMarkedForeignSView cache

public theorem jointMarkedAssembleSTyped {Other : Type u}
    (dag : List (Nat × StandaloneEverywhereDAGTable)) (marked : List (Nat × StandaloneValidHeaderFMMMarkedTable))
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (typed : StandaloneValidHeaderFMMCacheTagTyped "s" cache) :
    StandaloneValidHeaderFMMCacheTagTyped "s"
      (standaloneValidHeaderFMMMarkedAssemble dag marked (standaloneValidHeaderFMMMarkedForeign cache)) := by
  intro entry member atS
  rcases List.mem_append.mp member with front | foreign
  · rcases List.mem_append.mp front with dagEntry | markedEntry
    · obtain ⟨old, _, same⟩ := List.mem_map.mp dagEntry
      have tag := congrArg (fun e => e.1.1) same
      simp only at tag
      simp [atS] at tag
    · obtain ⟨old, _, same⟩ := List.mem_map.mp markedEntry
      have tag := congrArg (fun e => e.1.1) same
      simp only at tag
      simp [atS] at tag
  · exact typed entry (List.mem_filter.mp foreign).1 atS

theorem standalone_valid_header_fmm_shared_m3_joint_models {Other : Type u} (n : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMJointCacheModels cache) :
    StandaloneValidHeaderFMMJointCacheModels (standaloneValidHeaderFMMSharedM3Query n cache).2 := by
  have marked := (standalone_valid_header_fmm_shared_m3_complete_models n cache valid.2).2.2
  have sView : standaloneValidHeaderFMMCacheView "s" (standaloneValidHeaderFMMSharedM3Query n cache).2 =
      standaloneValidHeaderFMMCacheView "s" cache := jointMarkedAssembleSView _ _ cache
  have sTyped : StandaloneValidHeaderFMMCacheTagTyped "s" (standaloneValidHeaderFMMSharedM3Query n cache).2 :=
    jointMarkedAssembleSTyped _ _ cache valid.1.2.2
  refine ⟨⟨?_, marked.2.1, sTyped⟩, marked⟩
  refine ⟨marked.1.1, ?_⟩
  dsimp only [standaloneValidHeaderFMMSharedProject]
  rw [sView]
  exact valid.1.1.2

public theorem jointSSDForeignMarkedView {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedCacheView (standaloneValidHeaderFMMCacheForeign cache) =
      standaloneValidHeaderFMMMarkedCacheView cache := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨⟨tag,n⟩,payload⟩
    simp only [ standaloneValidHeaderFMMCacheForeign] at ih
    by_cases d : tag = "d"
    · subst tag; cases payload with
      | inl _ => simp [standaloneValidHeaderFMMCacheForeign, standaloneValidHeaderFMMMarkedCacheView, ih]
      | inr p => cases p <;> simp [standaloneValidHeaderFMMCacheForeign, standaloneValidHeaderFMMMarkedCacheView, ih]
    · by_cases s : tag = "s"
      · subst tag; cases payload with
        | inl _ => simp [standaloneValidHeaderFMMCacheForeign, standaloneValidHeaderFMMMarkedCacheView, ih]
        | inr p => cases p <;> simp [standaloneValidHeaderFMMCacheForeign, standaloneValidHeaderFMMMarkedCacheView, ih]
      · cases payload with
        | inl _ => simp [standaloneValidHeaderFMMCacheForeign, standaloneValidHeaderFMMMarkedCacheView, d, s, ih]
        | inr p => cases p <;> simp [standaloneValidHeaderFMMCacheForeign, standaloneValidHeaderFMMMarkedCacheView, d, s, ih]

public theorem jointSSDAssembleMarkedView {Other : Type u}
    (dag ssd : List (Nat × StandaloneEverywhereDAGTable)) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedCacheView
      (standaloneValidHeaderFMMCacheAssemble dag ssd (standaloneValidHeaderFMMCacheForeign cache)) =
      standaloneValidHeaderFMMMarkedCacheView cache := by
  have absent : ∀ tag : String, ∀ entries : List (Nat × StandaloneEverywhereDAGTable),
      standaloneValidHeaderFMMMarkedCacheView (standaloneValidHeaderFMMCacheEncode (Other := Sum StandaloneValidHeaderFMMMarkedTable Other) tag entries) = [] := by
    intro tag entries
    induction entries with
    | nil => rfl
    | cons entry rest ih =>
      simp only [standaloneValidHeaderFMMCacheEncode] at ih
      simp [standaloneValidHeaderFMMCacheEncode, standaloneValidHeaderFMMMarkedCacheView, ih]
  simp only [standaloneValidHeaderFMMCacheAssemble, standalone_valid_header_fmm_marked_view_append,
    absent, List.nil_append]
  exact jointSSDForeignMarkedView cache

public theorem jointSSDAssembleMarkedTyped {Other : Type u}
    (dag ssd : List (Nat × StandaloneEverywhereDAGTable)) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (typed : StandaloneValidHeaderFMMMarkedCacheTagTyped cache) :
    StandaloneValidHeaderFMMMarkedCacheTagTyped
      (standaloneValidHeaderFMMCacheAssemble dag ssd (standaloneValidHeaderFMMCacheForeign cache)) := by
  intro entry member atM
  rcases List.mem_append.mp member with front | foreign
  · rcases List.mem_append.mp front with dagEntry | ssdEntry
    · obtain ⟨old, _, same⟩ := List.mem_map.mp dagEntry
      have tag := congrArg (fun e => e.1.1) same
      simp only at tag
      simp [atM] at tag
    · obtain ⟨old, _, same⟩ := List.mem_map.mp ssdEntry
      have tag := congrArg (fun e => e.1.1) same
      simp only at tag
      simp [atM] at tag
  · exact typed entry (List.mem_filter.mp foreign).1 atM

theorem standalone_valid_header_fmm_SSD_assemble_joint_models {Other : Type u}
    (state : StandaloneValidHeaderFMMSSDState) (stateValid : StandaloneValidHeaderFMMSSDCacheModels state)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMJointCacheModels cache) :
    StandaloneValidHeaderFMMJointCacheModels
      (standaloneValidHeaderFMMCacheAssemble (state.dag.map (fun entry => (entry.1.2,entry.2)))
        state.ssd (standaloneValidHeaderFMMCacheForeign cache)) := by
  let updated := standaloneValidHeaderFMMCacheAssemble (state.dag.map (fun entry => (entry.1.2,entry.2)))
    state.ssd (standaloneValidHeaderFMMCacheForeign cache)
  have project := standalone_valid_header_fmm_shared_project_assembled state stateValid cache
  have typed := standalone_valid_header_fmm_cache_assembled_typed (state.dag.map (fun entry => (entry.1.2,entry.2))) state.ssd cache
  have markedView := jointSSDAssembleMarkedView (state.dag.map (fun entry => (entry.1.2,entry.2))) state.ssd cache
  have markedTyped := jointSSDAssembleMarkedTyped (state.dag.map (fun entry => (entry.1.2,entry.2))) state.ssd cache valid.2.2.2
  refine ⟨⟨?_, typed⟩, ⟨?_, typed.1, markedTyped⟩⟩
  · rw [project]; exact stateValid
  · refine ⟨?_, ?_⟩
    · exact (show StandaloneEverywhereDAGCacheModels (standaloneValidHeaderFMMSharedProject updated).dag from
        project ▸ stateValid.1)
    · dsimp only [standaloneValidHeaderFMMMarkedSharedProject]
      rw [markedView]
      exact valid.2.1.2

public theorem jointSSDAssembleForeignLookup {Other : Type u}
    (dag ssd : List (Nat × StandaloneEverywhereDAGTable)) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (key : String × Nat) (notD : key.1 ≠ "d") (notS : key.1 ≠ "s") :
    (standaloneValidHeaderFMMCacheAssemble dag ssd (standaloneValidHeaderFMMCacheForeign cache)).lookup key = cache.lookup key := by
  rcases key with ⟨tag,n⟩
  unfold standaloneValidHeaderFMMCacheAssemble
  rw [List.lookup_append, List.lookup_append, standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_cache_encode_lookup, standalone_valid_header_fmm_cache_foreign_lookup]
  simp only [ite_eq_right notD, ite_eq_right notS,
    ite_eq_right (show ¬ (tag = "d" ∨ tag = "s") from fun hit => hit.elim notD notS), Option.none_or]

public theorem jointM3QueryForeignLookup {Other : Type u} (n : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (key : String × Nat)
    (notD : key.1 ≠ "d") (notM : key.1 ≠ "m3") :
    (standaloneValidHeaderFMMSharedM3Query n cache).2.lookup key = cache.lookup key := by
  rcases key with ⟨tag,n⟩
  change (standaloneValidHeaderFMMMarkedAssemble _ _ (standaloneValidHeaderFMMMarkedForeign cache)).lookup (tag,n) = _
  unfold standaloneValidHeaderFMMMarkedAssemble
  rw [List.lookup_append, List.lookup_append, standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_marked_encode_lookup, standalone_valid_header_fmm_marked_foreign_lookup]
  simp only [ite_eq_right notD, ite_eq_right notM,
    ite_eq_right (show ¬ (tag = "d" ∨ tag = "m3") from fun hit => hit.elim notD notM), Option.none_or]

def standaloneValidHeaderFMMSharedIsCoreQuery {Other : Type} (kg : List (Nat × Nat)) (c mult : Nat)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMMarkedSharedCache Other :=
  let cores := standaloneValidHeaderFMMReturnCoreQuery c cache
  let rows := standaloneValidHeaderFMMIsCoreRowsQuery kg c mult cores.1 table
    (standaloneValidHeaderFMMSharedProject cores.2)
  (rows.1, standaloneValidHeaderFMMCacheAssemble
    (rows.2.dag.map (fun entry => (entry.1.2,entry.2))) rows.2.ssd
    (standaloneValidHeaderFMMCacheForeign cores.2))

theorem standalone_valid_header_fmm_shared_Is_core_WHOLE_graph_joint_models
    {Other V : Type} (k g : Nat) (rest : List (Nat × Nat)) (c mult : Nat) (core : 2 ≤ c)
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (shape : FlatMarkedLiteralShape vertices.elements.length ((k,g)::rest) c)
    (labelsNative : flatMarkedLabelsNative (vertices.elements.length - 3)
      (flatMarkedCoreReturnLabelGroups ((k,g)::rest) c) = some mult)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (valid : StandaloneValidHeaderFMMJointCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMSharedIsCoreQuery ((k,g)::rest) c mult table cache).1 observe =
      weightedTableObservation table observe +
        ((flatMarkedOriginalReturnProfileGraphListing vertices h x r ((k,g)::rest) c).elements.map
          (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum ∧
    StandaloneValidHeaderFMMJointCacheModels
      (standaloneValidHeaderFMMSharedIsCoreQuery ((k,g)::rest) c mult table cache).2 := by
  have updated := standalone_valid_header_fmm_shared_m3_joint_models (c - 1) cache valid
  have rows := standalone_valid_header_fmm_Is_core_rows_WHOLE_original_profile_graph_models
    k g rest c mult core vertices h x r hx hr xr shape labelsNative cache valid.2 table
    (standaloneValidHeaderFMMSharedProject (standaloneValidHeaderFMMReturnCoreQuery c cache).2) updated.1.1 observe
  exact ⟨rows.1, standalone_valid_header_fmm_SSD_assemble_joint_models _ rows.2 _ updated⟩

theorem standalone_valid_header_fmm_shared_Is_core_foreign_lookup
    {Other : Type} (kg : List (Nat × Nat)) (c mult : Nat) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (key : String × Nat)
    (notD : key.1 ≠ "d") (notS : key.1 ≠ "s") (notM : key.1 ≠ "m3") :
    (standaloneValidHeaderFMMSharedIsCoreQuery kg c mult table cache).2.lookup key = cache.lookup key := by
  exact (jointSSDAssembleForeignLookup _ _ (standaloneValidHeaderFMMReturnCoreQuery c cache).2 key notD notS).trans
    (jointM3QueryForeignLookup (c - 1) cache key notD notM)

end ReducibleFlow.Formal

