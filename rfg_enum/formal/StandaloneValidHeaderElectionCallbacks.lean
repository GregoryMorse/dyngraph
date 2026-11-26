module
public import StandaloneValidHeaderStrongFrontendHistory
public import StandaloneEverywhereVall
public import ElectionStrongKernelCounting

@[expose] public section

/-! The actual positive vmode comprehension calls the existing source
Vall or public cached SOME evaluator in increasing order. No count oracle
or hypothetical callback is used; both returned cache contexts persist. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderElectionCallbackCaches := StandaloneEverywhereFlatState × StandaloneValidHeaderStrongSomeCaches

def StandaloneValidHeaderElectionCallbackModels (state : StandaloneValidHeaderElectionCallbackCaches) : Prop :=
  StandaloneEverywhereFlatModels state.fst ∧ StandaloneValidHeaderStrongSomeCachesModels state.snd

def standaloneValidHeaderElectionCallback (mode : ElectionMode) (n : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) : Int × StandaloneValidHeaderElectionCallbackCaches :=
  match mode with
  | .every =>
    let result := standaloneEverywhereVallQuery (n : Int) state.fst
    ((result.fst : Int), (result.snd, state.snd))
  | .some =>
    let result := standaloneValidHeaderStrongSomeCachedQuery n state.snd
    (result.fst.getD 0, (state.fst, result.snd))

theorem standalone_valid_header_election_callback_models (mode : ElectionMode) (n : Nat) (positive : 0 < n)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : StandaloneValidHeaderElectionCallbackModels state) :
    (standaloneValidHeaderElectionCallback mode n state).fst = (StrongElectionKernelNumber mode n : Int) ∧
      StandaloneValidHeaderElectionCallbackModels (standaloneValidHeaderElectionCallback mode n state).snd := by
  cases mode with
  | every =>
    have result := standalone_everywhere_vall_query_models (n : Int) state.fst models.1
    constructor
    · change ((_ : Nat) : Int) = _
      rw [result.1, Int.toNat_natCast, a400123_native_export, a400123_literal_count, strong_election_every_kernel]
    · exact ⟨result.2, models.2⟩
  | some =>
    have result := standalone_valid_header_strong_some_cached_query_models n state.snd models.2
    constructor
    · change (standaloneValidHeaderStrongSomeCachedQuery n state.snd).fst.getD 0 = _
      rw [result.1, Option.getD_some, standaloneValidHeaderStrongSomePublicValue, ite_eq_right (by omega), strong_election_some_kernel]
    · exact ⟨models.1, result.2⟩

theorem standalone_valid_header_election_some_callback_no_default (n : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : StandaloneValidHeaderElectionCallbackModels state) :
    (standaloneValidHeaderStrongSomeCachedQuery n state.snd).fst.isSome = true := by
  rw [(standalone_valid_header_strong_some_cached_query_models n state.snd models.2).1]
  rfl

def standaloneValidHeaderElectionCallbackRun (mode : ElectionMode) :
    List Nat → StandaloneValidHeaderElectionCallbackCaches → List Int × StandaloneValidHeaderElectionCallbackCaches
  | [], state => ([], state)
  | n :: indices, state =>
    let first := standaloneValidHeaderElectionCallback mode n state
    let later := standaloneValidHeaderElectionCallbackRun mode indices first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_election_callback_run_models (mode : ElectionMode) (indices : List Nat)
    (positive : ∀ n ∈ indices, 0 < n) (state : StandaloneValidHeaderElectionCallbackCaches)
    (models : StandaloneValidHeaderElectionCallbackModels state) :
    (standaloneValidHeaderElectionCallbackRun mode indices state).fst = indices.map (fun n => (StrongElectionKernelNumber mode n : Int)) ∧
      StandaloneValidHeaderElectionCallbackModels (standaloneValidHeaderElectionCallbackRun mode indices state).snd := by
  induction indices generalizing state with
  | nil => exact ⟨rfl, models⟩
  | cons n indices ih =>
    have first := standalone_valid_header_election_callback_models mode n (positive n List.mem_cons_self) state models
    have later := ih (fun k member => positive k (List.mem_cons_of_mem n member)) _ first.2
    exact ⟨by change _ :: _ = _; rw [first.1, later.1]; rfl, later.2⟩

def standaloneValidHeaderElectionCallbackInitial : StandaloneValidHeaderElectionCallbackCaches :=
  (([], [], none), ([], [], [], [], [], [], [], []))

theorem standalone_valid_header_election_callback_initial_models :
    StandaloneValidHeaderElectionCallbackModels standaloneValidHeaderElectionCallbackInitial :=
  ⟨standalone_everywhere_flat_empty_models, standalone_valid_header_strong_some_caches_empty_models⟩

def standaloneValidHeaderElectionVmode (mode : ElectionMode) (bound : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) : List Int × StandaloneValidHeaderElectionCallbackCaches :=
  let run := standaloneValidHeaderElectionCallbackRun mode (List.range' 1 bound) state
  (0 :: run.fst, run.snd)

theorem standalone_valid_header_election_vmode_models (mode : ElectionMode) (bound : Nat)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : StandaloneValidHeaderElectionCallbackModels state) :
    (standaloneValidHeaderElectionVmode mode bound state).fst =
        0 :: (List.range bound).map (fun i => (StrongElectionKernelNumber mode (i + 1) : Int)) ∧
      StandaloneValidHeaderElectionCallbackModels (standaloneValidHeaderElectionVmode mode bound state).snd := by
  have run := standalone_valid_header_election_callback_run_models mode (List.range' 1 bound)
    (fun n member => by have limits := List.mem_range'.mp member; omega) state models
  constructor
  · change 0 :: _ = _
    rw [run.1, List.range'_eq_map_range, List.map_map]
    simp only [Function.comp_def, Nat.add_comm 1]
  · exact run.2

end ReducibleFlow.Formal

