module
public import StandaloneValidHeaderFMMIsLastLoop
public import StandaloneValidHeaderFMMJointCache

@[expose] public section

/-! Actual Is last-cone query chronology: Y before optional cone, then every
reverse-loop iteration. Joint d/s/m3/sm3 and all foreign lookups are preserved. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderFMMIsLastFactorQuery (c lastIndex sufg : Nat) (cell : (Nat × Nat) × Nat)
    (state : StandaloneValidHeaderFMMSSDState) : Nat × StandaloneValidHeaderFMMSSDState :=
  let y := standaloneValidHeaderFMMYQuery cell.1.2 (c + sufg) state
  let f := y.1.toNat * (((1 : Nat) <<< (c + sufg)) - (if cell.1.2 = 0 then 1 else 0))
  if cell.2 = lastIndex then (f,y.2) else
    let cone := standaloneValidHeaderFMMConeQuery (1 + cell.1.1) y.2
    (f * cone.1.toNat,cone.2)

theorem standalone_valid_header_fmm_Is_last_factor_query_models (c lastIndex sufg : Nat)
    (cell : (Nat × Nat) × Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMIsLastFactorQuery c lastIndex sufg cell state).1 =
      standaloneValidHeaderFMMIsLastFactor c lastIndex sufg cell ∧
    StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMIsLastFactorQuery c lastIndex sufg cell state).2 := by
  have y := standalone_valid_header_fmm_y_query_models cell.1.2 (c + sufg) state valid
  by_cases last : cell.2 = lastIndex
  · simp only [standaloneValidHeaderFMMIsLastFactorQuery,standaloneValidHeaderFMMIsLastFactor,ite_eq_left last]
    exact ⟨(by rw [y.1,Int.toNat_natCast]),y.2⟩
  · have cone := standalone_valid_header_fmm_cone_query_models (1 + cell.1.1) (by omega)
      (standaloneValidHeaderFMMYQuery cell.1.2 (c + sufg) state).2 y.2
    simp only [standaloneValidHeaderFMMIsLastFactorQuery,standaloneValidHeaderFMMIsLastFactor,ite_eq_right last]
    exact ⟨(by rw [y.1,Int.toNat_natCast,cone.1]),cone.2⟩

def standaloneValidHeaderFMMIsLastLoopQuery : List ((Nat × Nat) × Nat) → Nat → Nat → Nat → Nat →
    StandaloneValidHeaderFMMSSDState → Nat × StandaloneValidHeaderFMMSSDState
  | [], _, _, _, w, state => (w,state)
  | cell :: rest, c, lastIndex, sufg, w, state =>
      let factor := standaloneValidHeaderFMMIsLastFactorQuery c lastIndex sufg cell state
      standaloneValidHeaderFMMIsLastLoopQuery rest c lastIndex (sufg + cell.1.2) (w * factor.1) factor.2

theorem standalone_valid_header_fmm_Is_last_loop_query_models (cells : List ((Nat × Nat) × Nat))
    (c lastIndex sufg w : Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMIsLastLoopQuery cells c lastIndex sufg w state).1 =
      standaloneValidHeaderFMMIsLastLoop cells c lastIndex sufg w ∧
    StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMIsLastLoopQuery cells c lastIndex sufg w state).2 := by
  induction cells generalizing sufg w state with
  | nil => exact ⟨rfl,valid⟩
  | cons cell rest ih =>
    have factor := standalone_valid_header_fmm_Is_last_factor_query_models c lastIndex sufg cell state valid
    have later := ih (sufg + cell.1.2) (w * (standaloneValidHeaderFMMIsLastFactorQuery c lastIndex sufg cell state).1)
      (standaloneValidHeaderFMMIsLastFactorQuery c lastIndex sufg cell state).2 factor.2
    exact ⟨later.1.trans (by rw [factor.1]; rfl),later.2⟩

def standaloneValidHeaderFMMIsLastSourceQuery (kg : List (Nat × Nat)) (c : Nat)
    (state : StandaloneValidHeaderFMMSSDState) : Nat × StandaloneValidHeaderFMMSSDState :=
  standaloneValidHeaderFMMIsLastLoopQuery kg.zipIdx.reverse c (kg.length - 1) 0 1 state

def standaloneValidHeaderFMMSharedIsLastLoopQuery {Other : Type} (kg : List (Nat × Nat)) (c : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let loop := standaloneValidHeaderFMMIsLastSourceQuery kg c (standaloneValidHeaderFMMSharedProject cache)
  (loop.1,standaloneValidHeaderFMMCacheAssemble (loop.2.dag.map (fun entry => (entry.1.2,entry.2))) loop.2.ssd
    (standaloneValidHeaderFMMCacheForeign cache))

theorem standalone_valid_header_fmm_shared_Is_last_loop_foreign_lookup {Other : Type}
    (kg : List (Nat × Nat)) (c : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (key : String × Nat) (notD : key.1 ≠ "d") (notS : key.1 ≠ "s") :
    (standaloneValidHeaderFMMSharedIsLastLoopQuery kg c cache).2.lookup key = cache.lookup key := by
  rcases key with ⟨tag,n⟩
  unfold standaloneValidHeaderFMMSharedIsLastLoopQuery standaloneValidHeaderFMMCacheAssemble
  rw [List.lookup_append,List.lookup_append,standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_cache_encode_lookup,standalone_valid_header_fmm_cache_foreign_lookup]
  simp only [ite_eq_right notD,ite_eq_right notS,
    ite_eq_right (show ¬ (tag = "d" ∨ tag = "s") from fun hit => hit.elim notD notS),Option.none_or]

theorem standalone_valid_header_fmm_shared_Is_last_loop_joint_sm3_models {Other : Type}
    (kg : List (Nat × Nat)) (c : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    (standaloneValidHeaderFMMSharedIsLastLoopQuery kg c cache).1 = standaloneValidHeaderFMMIsLastSource kg c ∧
      StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMSharedIsLastLoopQuery kg c cache).2 := by
  have loop := standalone_valid_header_fmm_Is_last_loop_query_models kg.zipIdx.reverse c (kg.length - 1) 0 1
    (standaloneValidHeaderFMMSharedProject cache) valid.1.1.1
  refine ⟨loop.1,standalone_valid_header_fmm_SSD_assemble_joint_models _ loop.2 cache valid.1,?_⟩
  intro n payload hit
  have old := standalone_valid_header_fmm_shared_Is_last_loop_foreign_lookup kg c cache ("sm3",n) (by change "sm3" ≠ "d"; decide) (by change "sm3" ≠ "s"; decide)
  rw [old] at hit
  exact valid.2 n payload hit

def standaloneValidHeaderFMMIsLastPreparedQuery {Other : Type} (kg : List (Nat × Nat)) (c lastConeSize : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    Nat × FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let loop := standaloneValidHeaderFMMSharedIsLastLoopQuery kg c cache
  let p2 := standaloneValidHeaderFMMP2Query lastConeSize loop.2
  (loop.1,p2.1,p2.2)

theorem standalone_valid_header_fmm_Is_last_prepared_WHOLE_graph_models
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (interior : 1 ≤ k)
    (shape : FlatMarkedLiteralShape vertices.elements.length (front ++ [(k,g)]) c)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) :
    let prepared := standaloneValidHeaderFMMIsLastPreparedQuery (front ++ [(k,g)]) c (1 + k) cache
    ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c).elements.map
      (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum =
      (((flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedLastConeLabelGroups front k g c)).getD 0 *
        FlatStrongNumber c * prepared.1 : Nat) : Int) * weightedTableObservation prepared.2.1 observe ∧
      StandaloneValidHeaderFMMSMCacheModels prepared.2.2 := by
  have loop := standalone_valid_header_fmm_shared_Is_last_loop_joint_sm3_models (front ++ [(k,g)]) c cache valid
  have initial := standalone_valid_header_fmm_P2_actual_sm3_query_native_observation (1 + k) (by omega) cache valid observe
  have after := standalone_valid_header_fmm_P2_actual_sm3_query_native_observation (1 + k) (by omega)
    (standaloneValidHeaderFMMSharedIsLastLoopQuery (front ++ [(k,g)]) c cache).2 loop.2 observe
  have graphs := standalone_valid_header_fmm_Is_last_literal_loop_WHOLE_original_graph_count
    vertices h x r hx hr xr front k g c interior shape cache valid observe
  refine ⟨?_,after.2⟩
  change _ = (((flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedLastConeLabelGroups front k g c)).getD 0 *
    FlatStrongNumber c * (standaloneValidHeaderFMMSharedIsLastLoopQuery (front ++ [(k,g)]) c cache).1 : Nat) : Int) *
      weightedTableObservation (standaloneValidHeaderFMMP2Query (1 + k)
        (standaloneValidHeaderFMMSharedIsLastLoopQuery (front ++ [(k,g)]) c cache).2).1 observe
  rw [loop.1,after.1,← initial.1]
  exact graphs

theorem standalone_valid_header_fmm_Is_last_prepared_foreign_lookup {Other : Type}
    (kg : List (Nat × Nat)) (c lastConeSize : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (key : String × Nat) (notD : key.1 ≠ "d") (notS : key.1 ≠ "s")
    (notM : key.1 ≠ "m3") (notSM : key.1 ≠ "sm3") :
    (standaloneValidHeaderFMMIsLastPreparedQuery kg c lastConeSize cache).2.2.lookup key = cache.lookup key :=
  (standalone_valid_header_fmm_P2_actual_foreign_lookup lastConeSize
    (standaloneValidHeaderFMMSharedIsLastLoopQuery kg c cache).2 key notD notM notSM).trans
    (standalone_valid_header_fmm_shared_Is_last_loop_foreign_lookup kg c cache key notD notS)

end ReducibleFlow.Formal

