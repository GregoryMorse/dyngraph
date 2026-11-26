module
public import OeisDegreeSourceSinkFamilies

@[expose] public section

/-! Actual _monotone_cache state: one longest integer series per Bool flag,
miss or len<=request recomputes, shorter requests reuse every exact getter.
All invariants instantiated to the ACTUAL whole _init_finally_v producer and its literal complete entry count. -/
namespace ReducibleFlow.Formal

abbrev DegreeSourceSinkCache := Bool → Option (List Int)

noncomputable def DegreeSourceSinkSeriesModels (loops : Bool) (values : List Int) : Prop :=
  ∀ row, row < values.length → values.getD row 0 = (OeisDegreeSourceSinkEntryNumber loops row : Int)

noncomputable def DegreeSourceSinkCacheModels (cache : DegreeSourceSinkCache) : Prop :=
  ∀ loops values, cache loops = some values → DegreeSourceSinkSeriesModels loops values

theorem degree_source_sink_native_series_models (loops : Bool) (bound : Nat) :
    DegreeSourceSinkSeriesModels loops (pythonDegreeEndpointSource loops bound) := by
  intro row within
  rw [python_degree_endpoint_source_length] at within
  exact oeis_degree_source_sink_actual_whole_native_count loops bound row (by omega)

def degreeSourceSinkCacheWrite (cache : DegreeSourceSinkCache) (request : Nat) (loops : Bool) : List Int × DegreeSourceSinkCache :=
  let values := pythonDegreeEndpointSource loops request
  (values, fun flag => if flag = loops then some values else cache flag)

def degreeSourceSinkCacheStep (cache : DegreeSourceSinkCache) (request : Nat) (loops : Bool) : List Int × DegreeSourceSinkCache :=
  match cache loops with
  | none => degreeSourceSinkCacheWrite cache request loops
  | some current => if current.length ≤ request then degreeSourceSinkCacheWrite cache request loops else (current, cache)

theorem degree_source_sink_cache_write_complete (cache : DegreeSourceSinkCache) (valid : DegreeSourceSinkCacheModels cache)
    (request : Nat) (loops : Bool) :
    DegreeSourceSinkSeriesModels loops (degreeSourceSinkCacheWrite cache request loops).fst ∧
      request < (degreeSourceSinkCacheWrite cache request loops).fst.length ∧
      DegreeSourceSinkCacheModels (degreeSourceSinkCacheWrite cache request loops).snd := by
  refine ⟨degree_source_sink_native_series_models loops request, ?_, ?_⟩
  · change request < (pythonDegreeEndpointSource loops request).length
    rw [python_degree_endpoint_source_length]
    exact Nat.lt_succ_self _
  · intro flag values stored
    change (if flag = loops then some (pythonDegreeEndpointSource loops request) else cache flag) = some values at stored
    by_cases same : flag = loops
    · rw [ite_eq_left same] at stored
      cases Option.some.inj stored
      subst flag
      exact degree_source_sink_native_series_models loops request
    · rw [ite_eq_right same] at stored
      exact valid flag values stored

theorem degree_source_sink_cache_step_complete (cache : DegreeSourceSinkCache) (valid : DegreeSourceSinkCacheModels cache)
    (request : Nat) (loops : Bool) :
    DegreeSourceSinkSeriesModels loops (degreeSourceSinkCacheStep cache request loops).fst ∧
      request < (degreeSourceSinkCacheStep cache request loops).fst.length ∧
      DegreeSourceSinkCacheModels (degreeSourceSinkCacheStep cache request loops).snd := by
  unfold degreeSourceSinkCacheStep
  cases stored : cache loops with
  | none => exact degree_source_sink_cache_write_complete cache valid request loops
  | some current =>
    dsimp only
    by_cases recompute : current.length ≤ request
    · rw [ite_eq_left recompute]
      exact degree_source_sink_cache_write_complete cache valid request loops
    · rw [ite_eq_right recompute]
      exact ⟨valid loops current stored, Nat.lt_of_not_ge recompute, valid⟩

def degreeSourceSinkCacheRun : List (Nat × Bool) → DegreeSourceSinkCache
  | [] => fun _ => none
  | request :: earlier => (degreeSourceSinkCacheStep (degreeSourceSinkCacheRun earlier) request.fst request.snd).snd

theorem degree_source_sink_actual_cache_execution_models (requests : List (Nat × Bool)) :
    DegreeSourceSinkCacheModels (degreeSourceSinkCacheRun requests) := by
  induction requests with
  | nil => intro loops values stored; cases stored
  | cons request earlier ih => exact (degree_source_sink_cache_step_complete _ ih request.fst request.snd).2.2

theorem degree_source_sink_actual_cached_query (requests : List (Nat × Bool)) (n : Nat) (loops : Bool) :
    ((degreeSourceSinkCacheStep (degreeSourceSinkCacheRun requests) n loops).fst).getD n 0 =
      (OeisDegreeSourceSinkEntryNumber loops n : Int) := by
  have complete := degree_source_sink_cache_step_complete (degreeSourceSinkCacheRun requests)
    (degree_source_sink_actual_cache_execution_models requests) n loops
  exact complete.1 n complete.2.1

theorem degree_source_sink_cache_other_flag_unchanged (cache : DegreeSourceSinkCache) (request : Nat)
    (loops flag : Bool) (different : flag ≠ loops) :
    (degreeSourceSinkCacheStep cache request loops).snd flag = cache flag := by
  unfold degreeSourceSinkCacheStep
  cases cache loops with
  | none => exact ite_eq_right different
  | some current =>
    dsimp only
    by_cases recompute : current.length ≤ request
    · rw [ite_eq_left recompute]
      exact ite_eq_right different
    · rw [ite_eq_right recompute]

theorem degree_source_sink_native_every_bound_getter (loops : Bool) (first second row : Nat)
    (firstBound : row ≤ first) (secondBound : row ≤ second) :
    (pythonDegreeEndpointSource loops first).getD row 0 = (pythonDegreeEndpointSource loops second).getD row 0 := by
  rw [oeis_degree_source_sink_actual_whole_native_count loops first row firstBound,
    oeis_degree_source_sink_actual_whole_native_count loops second row secondBound]

theorem degree_source_sink_actual_cache_reuses_longer (cache : DegreeSourceSinkCache) (request : Nat)
    (loops : Bool) (current : List Int) (stored : cache loops = some current) (longer : request < current.length) :
    degreeSourceSinkCacheStep cache request loops = (current, cache) := by
  rw [degreeSourceSinkCacheStep, stored]
  dsimp only
  rw [ite_eq_right (by omega : ¬ current.length ≤ request)]

theorem degree_source_sink_actual_cache_recomputes_full (cache : DegreeSourceSinkCache) (request : Nat)
    (loops : Bool) (current : List Int) (stored : cache loops = some current) (insufficient : current.length ≤ request) :
    degreeSourceSinkCacheStep cache request loops = degreeSourceSinkCacheWrite cache request loops := by
  rw [degreeSourceSinkCacheStep, stored]
  dsimp only
  rw [ite_eq_left insufficient]

def degreeSourceSinkChronologicalCache (requests : List (Nat × Bool)) : DegreeSourceSinkCache :=
  requests.foldl (fun cache request => (degreeSourceSinkCacheStep cache request.fst request.snd).snd) (fun _ => none)

theorem degree_source_sink_actual_chronological_cache_models (requests : List (Nat × Bool)) :
    DegreeSourceSinkCacheModels (degreeSourceSinkChronologicalCache requests) := by
  have preserved : ∀ requests : List (Nat × Bool), ∀ cache : DegreeSourceSinkCache,
      DegreeSourceSinkCacheModels cache → DegreeSourceSinkCacheModels
        (requests.foldl (fun stored request => (degreeSourceSinkCacheStep stored request.fst request.snd).snd) cache) := by
    intro requests
    induction requests with
    | nil => intro cache valid; exact valid
    | cons request requests ih =>
      intro cache valid
      exact ih _ (degree_source_sink_cache_step_complete cache valid request.fst request.snd).2.2
  exact preserved requests (fun _ => none) (by intro loops values stored; cases stored)

theorem degree_source_sink_actual_chronological_cached_query (requests : List (Nat × Bool)) (n : Nat) (loops : Bool) :
    ((degreeSourceSinkCacheStep (degreeSourceSinkChronologicalCache requests) n loops).fst).getD n 0 =
      (OeisDegreeSourceSinkEntryNumber loops n : Int) := by
  have complete := degree_source_sink_cache_step_complete (degreeSourceSinkChronologicalCache requests)
    (degree_source_sink_actual_chronological_cache_models requests) n loops
  exact complete.1 n complete.2.1

end ReducibleFlow.Formal

