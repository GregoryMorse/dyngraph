module
public import OeisPairedEndpointFamilies

@[expose] public section

/-! Actual _monotone_cache state: one longest integer series per Bool flag,
miss or len<=request recomputes, shorter requests reuse every exact getter.
All invariants instantiated to the ACTUAL whole _doubly_pointed producer and its literal complete entry count. -/
namespace ReducibleFlow.Formal

abbrev DoublyPointedCache := Bool → Option (List Int)

noncomputable def DoublyPointedSeriesModels (loops : Bool) (values : List Int) : Prop :=
  ∀ row, row < values.length → values.getD row 0 = (OeisPairedEndpointEntryNumber loops row : Int)

noncomputable def DoublyPointedCacheModels (cache : DoublyPointedCache) : Prop :=
  ∀ loops values, cache loops = some values → DoublyPointedSeriesModels loops values

theorem doubly_pointed_native_series_models (loops : Bool) (bound : Nat) :
    DoublyPointedSeriesModels loops (pythonDoublyPointedSource loops bound) := by
  intro row within
  rw [python_doubly_pointed_source_length] at within
  exact oeis_paired_endpoint_actual_whole_native_count loops bound row (by omega)

def doublyPointedCacheWrite (cache : DoublyPointedCache) (request : Nat) (loops : Bool) : List Int × DoublyPointedCache :=
  let values := pythonDoublyPointedSource loops request
  (values, fun flag => if flag = loops then some values else cache flag)

def doublyPointedCacheStep (cache : DoublyPointedCache) (request : Nat) (loops : Bool) : List Int × DoublyPointedCache :=
  match cache loops with
  | none => doublyPointedCacheWrite cache request loops
  | some current => if current.length ≤ request then doublyPointedCacheWrite cache request loops else (current, cache)

theorem doubly_pointed_cache_write_complete (cache : DoublyPointedCache) (valid : DoublyPointedCacheModels cache)
    (request : Nat) (loops : Bool) :
    DoublyPointedSeriesModels loops (doublyPointedCacheWrite cache request loops).fst ∧
      request < (doublyPointedCacheWrite cache request loops).fst.length ∧
      DoublyPointedCacheModels (doublyPointedCacheWrite cache request loops).snd := by
  refine ⟨doubly_pointed_native_series_models loops request, ?_, ?_⟩
  · change request < (pythonDoublyPointedSource loops request).length
    rw [python_doubly_pointed_source_length]
    exact Nat.lt_succ_self _
  · intro flag values stored
    change (if flag = loops then some (pythonDoublyPointedSource loops request) else cache flag) = some values at stored
    by_cases same : flag = loops
    · rw [ite_eq_left same] at stored
      cases Option.some.inj stored
      subst flag
      exact doubly_pointed_native_series_models loops request
    · rw [ite_eq_right same] at stored
      exact valid flag values stored

theorem doubly_pointed_cache_step_complete (cache : DoublyPointedCache) (valid : DoublyPointedCacheModels cache)
    (request : Nat) (loops : Bool) :
    DoublyPointedSeriesModels loops (doublyPointedCacheStep cache request loops).fst ∧
      request < (doublyPointedCacheStep cache request loops).fst.length ∧
      DoublyPointedCacheModels (doublyPointedCacheStep cache request loops).snd := by
  unfold doublyPointedCacheStep
  cases stored : cache loops with
  | none => exact doubly_pointed_cache_write_complete cache valid request loops
  | some current =>
    dsimp only
    by_cases recompute : current.length ≤ request
    · rw [ite_eq_left recompute]
      exact doubly_pointed_cache_write_complete cache valid request loops
    · rw [ite_eq_right recompute]
      exact ⟨valid loops current stored, Nat.lt_of_not_ge recompute, valid⟩

def doublyPointedCacheRun : List (Nat × Bool) → DoublyPointedCache
  | [] => fun _ => none
  | request :: earlier => (doublyPointedCacheStep (doublyPointedCacheRun earlier) request.fst request.snd).snd

theorem doubly_pointed_actual_cache_execution_models (requests : List (Nat × Bool)) :
    DoublyPointedCacheModels (doublyPointedCacheRun requests) := by
  induction requests with
  | nil => intro loops values stored; cases stored
  | cons request earlier ih => exact (doubly_pointed_cache_step_complete _ ih request.fst request.snd).2.2

theorem doubly_pointed_actual_cached_query (requests : List (Nat × Bool)) (n : Nat) (loops : Bool) :
    ((doublyPointedCacheStep (doublyPointedCacheRun requests) n loops).fst).getD n 0 =
      (OeisPairedEndpointEntryNumber loops n : Int) := by
  have complete := doubly_pointed_cache_step_complete (doublyPointedCacheRun requests)
    (doubly_pointed_actual_cache_execution_models requests) n loops
  exact complete.1 n complete.2.1

theorem doubly_pointed_cache_other_flag_unchanged (cache : DoublyPointedCache) (request : Nat)
    (loops flag : Bool) (different : flag ≠ loops) :
    (doublyPointedCacheStep cache request loops).snd flag = cache flag := by
  unfold doublyPointedCacheStep
  cases cache loops with
  | none => exact ite_eq_right different
  | some current =>
    dsimp only
    by_cases recompute : current.length ≤ request
    · rw [ite_eq_left recompute]
      exact ite_eq_right different
    · rw [ite_eq_right recompute]

theorem doubly_pointed_native_every_bound_getter (loops : Bool) (first second row : Nat)
    (firstBound : row ≤ first) (secondBound : row ≤ second) :
    (pythonDoublyPointedSource loops first).getD row 0 = (pythonDoublyPointedSource loops second).getD row 0 := by
  rw [oeis_paired_endpoint_actual_whole_native_count loops first row firstBound,
    oeis_paired_endpoint_actual_whole_native_count loops second row secondBound]

theorem doubly_pointed_actual_cache_reuses_longer (cache : DoublyPointedCache) (request : Nat)
    (loops : Bool) (current : List Int) (stored : cache loops = some current) (longer : request < current.length) :
    doublyPointedCacheStep cache request loops = (current, cache) := by
  rw [doublyPointedCacheStep, stored]
  dsimp only
  rw [ite_eq_right (by omega : ¬ current.length ≤ request)]

theorem doubly_pointed_actual_cache_recomputes_full (cache : DoublyPointedCache) (request : Nat)
    (loops : Bool) (current : List Int) (stored : cache loops = some current) (insufficient : current.length ≤ request) :
    doublyPointedCacheStep cache request loops = doublyPointedCacheWrite cache request loops := by
  rw [doublyPointedCacheStep, stored]
  dsimp only
  rw [ite_eq_left insufficient]

end ReducibleFlow.Formal

