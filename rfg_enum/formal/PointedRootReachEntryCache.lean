module
public import PointedRootReachEntrySeries

@[expose] public section

/-! Actual _monotone_cache state: one longest integer series per Bool flag,
miss or len<=request recomputes, shorter requests reuse every exact getter.
All invariants instantiated to genuine native rooted-reach tables. -/
namespace ReducibleFlow.Formal

abbrev PointedInitiallyCache := Bool → Option (List Int)

noncomputable def PointedInitiallySeriesModels (loops : Bool) (values : List Int) : Prop :=
  ∀ row, row < values.length → values.getD row 0 = (entryReachOrbitCount (finListing row) loops : Int)

noncomputable def PointedInitiallyCacheModels (cache : PointedInitiallyCache) : Prop :=
  ∀ loops values, cache loops = some values → PointedInitiallySeriesModels loops values

theorem pointed_initially_native_series_models (loops : Bool) (bound : Nat) :
    PointedInitiallySeriesModels loops (pointedInitiallyNativeSeries loops bound) := by
  intro row within
  rw [pointed_initially_native_series_length] at within
  exact pointed_initially_native_whole_orbit_getter loops bound row within

def pointedInitiallyCacheWrite (cache : PointedInitiallyCache) (request : Nat) (loops : Bool) : List Int × PointedInitiallyCache :=
  let values := pointedInitiallyNativeSeries loops request
  (values, fun flag => if flag = loops then some values else cache flag)

def pointedInitiallyCacheStep (cache : PointedInitiallyCache) (request : Nat) (loops : Bool) : List Int × PointedInitiallyCache :=
  match cache loops with
  | none => pointedInitiallyCacheWrite cache request loops
  | some current => if current.length ≤ request then pointedInitiallyCacheWrite cache request loops else (current, cache)

theorem pointed_initially_cache_write_complete (cache : PointedInitiallyCache) (valid : PointedInitiallyCacheModels cache)
    (request : Nat) (loops : Bool) :
    PointedInitiallySeriesModels loops (pointedInitiallyCacheWrite cache request loops).fst ∧
      request < (pointedInitiallyCacheWrite cache request loops).fst.length ∧
      PointedInitiallyCacheModels (pointedInitiallyCacheWrite cache request loops).snd := by
  refine ⟨pointed_initially_native_series_models loops request, ?_, ?_⟩
  · change request < (pointedInitiallyNativeSeries loops request).length
    rw [pointed_initially_native_series_length]
    exact Nat.lt_succ_self _
  · intro flag values stored
    change (if flag = loops then some (pointedInitiallyNativeSeries loops request) else cache flag) = some values at stored
    by_cases same : flag = loops
    · rw [ite_eq_left same] at stored
      cases Option.some.inj stored
      subst flag
      exact pointed_initially_native_series_models loops request
    · rw [ite_eq_right same] at stored
      exact valid flag values stored

theorem pointed_initially_cache_step_complete (cache : PointedInitiallyCache) (valid : PointedInitiallyCacheModels cache)
    (request : Nat) (loops : Bool) :
    PointedInitiallySeriesModels loops (pointedInitiallyCacheStep cache request loops).fst ∧
      request < (pointedInitiallyCacheStep cache request loops).fst.length ∧
      PointedInitiallyCacheModels (pointedInitiallyCacheStep cache request loops).snd := by
  unfold pointedInitiallyCacheStep
  cases stored : cache loops with
  | none => exact pointed_initially_cache_write_complete cache valid request loops
  | some current =>
    dsimp only
    by_cases recompute : current.length ≤ request
    · rw [ite_eq_left recompute]
      exact pointed_initially_cache_write_complete cache valid request loops
    · rw [ite_eq_right recompute]
      exact ⟨valid loops current stored, Nat.lt_of_not_ge recompute, valid⟩

def pointedInitiallyCacheRun : List (Nat × Bool) → PointedInitiallyCache
  | [] => fun _ => none
  | request :: earlier => (pointedInitiallyCacheStep (pointedInitiallyCacheRun earlier) request.fst request.snd).snd

theorem pointed_initially_actual_cache_execution_models (requests : List (Nat × Bool)) :
    PointedInitiallyCacheModels (pointedInitiallyCacheRun requests) := by
  induction requests with
  | nil => intro loops values stored; cases stored
  | cons request earlier ih => exact (pointed_initially_cache_step_complete _ ih request.fst request.snd).2.2

theorem pointed_initially_actual_cached_query (requests : List (Nat × Bool)) (n : Nat) (loops : Bool) :
    ((pointedInitiallyCacheStep (pointedInitiallyCacheRun requests) n loops).fst).getD n 0 =
      (entryReachOrbitCount (finListing n) loops : Int) := by
  have complete := pointed_initially_cache_step_complete (pointedInitiallyCacheRun requests)
    (pointed_initially_actual_cache_execution_models requests) n loops
  exact complete.1 n complete.2.1

theorem pointed_initially_cache_other_flag_unchanged (cache : PointedInitiallyCache) (request : Nat)
    (loops flag : Bool) (different : flag ≠ loops) :
    (pointedInitiallyCacheStep cache request loops).snd flag = cache flag := by
  unfold pointedInitiallyCacheStep
  cases cache loops with
  | none => exact ite_eq_right different
  | some current =>
    dsimp only
    by_cases recompute : current.length ≤ request
    · rw [ite_eq_left recompute]
      exact ite_eq_right different
    · rw [ite_eq_right recompute]

end ReducibleFlow.Formal

