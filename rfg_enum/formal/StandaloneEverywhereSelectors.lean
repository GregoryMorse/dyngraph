module
public import StandaloneEverywhereFlatStrong
public import StandaloneEverywhereVall

@[expose] public section

/-! The supplied standalone PROGRAM's two literal selector dictionaries,
five callbacks, signed cutoff, ordered range and persistent cache state. -/
namespace ReducibleFlow.Formal

abbrev StandaloneEverywhereProgramState := StandaloneEverywhereFlatState × StandaloneEverywhereDAGState

def StandaloneEverywhereProgramModels (state : StandaloneEverywhereProgramState) : Prop :=
  StandaloneEverywhereFlatModels state.1 ∧ StandaloneEverywhereDAGCacheModels state.2

def standaloneEverywhereProgramOffsets : List (String × Nat) :=
  [("labeled_strong_all_valid_headers", 1), ("sese_all_valid_blocks", 1),
    ("flat_plus_one_return", 0), ("flat_everywhere_reducible", 1), ("labeled_flat_strong", 1)]

def standaloneEverywhereProgramFunctions :
    List (String × (Nat → StandaloneEverywhereProgramState → Int × StandaloneEverywhereProgramState)) :=
  [("labeled_strong_all_valid_headers", fun n state =>
      let result := standaloneEverywhereVallQuery (n : Int) state.1
      ((result.1 : Int), (result.2, state.2))),
    ("sese_all_valid_blocks", fun n state =>
      (((standaloneEverywhereBlockCountTable n).getD n 0 : Int), state)),
    ("flat_plus_one_return", fun n state =>
      (((standaloneEverywhereReturnCountTable n).getD n 0 : Int), state)),
    ("flat_everywhere_reducible", fun n state =>
      let result := standaloneEverywhereFlatSourceQuery n state.1
      (result.1, (result.2, state.2))),
    ("labeled_flat_strong", fun n state =>
      let result := standaloneEverywhereFlatStrongQuery n state.2
      (result.1, (state.1, result.2)))]

noncomputable def standaloneEverywhereProgramCount (name : String) (n : Nat) : Int :=
  if name = "labeled_strong_all_valid_headers" then (A400123EntryNumber n : Int) else
  if name = "sese_all_valid_blocks" then (A400559EntryNumber n : Int) else
  if name = "flat_plus_one_return" then (A400124EntryNumber n : Int) else
  if name = "flat_everywhere_reducible" then (FlatNumber n : Int) else
  if name = "labeled_flat_strong" then (FlatStrongNumber n : Int) else 0

def standaloneEverywhereProgramRun
    (query : Nat → StandaloneEverywhereProgramState → Int × StandaloneEverywhereProgramState) :
    List Nat → StandaloneEverywhereProgramState → List Int × StandaloneEverywhereProgramState
  | [], state => ([], state)
  | n :: indices, state =>
    let first := query n state
    let later := standaloneEverywhereProgramRun query indices first.2
    (first.1 :: later.1, later.2)

def standaloneEverywhereProgramSequence (name : String) (nmax : Int)
    (state : StandaloneEverywhereProgramState) : Except String (List Int × StandaloneEverywhereProgramState) :=
  match standaloneEverywhereProgramOffsets.lookup name, standaloneEverywhereProgramFunctions.lookup name with
  | some offset, some query =>
    if nmax < (offset : Int) then .ok ([], state) else
      .ok (standaloneEverywhereProgramRun query (List.range' offset (nmax.toNat + 1 - offset)) state)
  | _, _ => .error ("unknown everywhere-reducible sequence: " ++ name)

noncomputable def standaloneEverywhereProgramExpected (name : String) (nmax : Int) : Except String (List Int) :=
  match standaloneEverywhereProgramOffsets.lookup name with
  | some offset =>
    if nmax < (offset : Int) then .ok [] else
      .ok ((List.range' offset (nmax.toNat + 1 - offset)).map (standaloneEverywhereProgramCount name))
  | none => .error ("unknown everywhere-reducible sequence: " ++ name)

theorem standalone_everywhere_program_callback_models (name : String) (offset : Nat)
    (query : Nat → StandaloneEverywhereProgramState → Int × StandaloneEverywhereProgramState)
    (offsetFound : standaloneEverywhereProgramOffsets.lookup name = some offset)
    (queryFound : standaloneEverywhereProgramFunctions.lookup name = some query)
    (n : Nat) (lower : offset ≤ n) (state : StandaloneEverywhereProgramState)
    (model : StandaloneEverywhereProgramModels state) :
    (query n state).1 = standaloneEverywhereProgramCount name n ∧
      StandaloneEverywhereProgramModels (query n state).2 := by
  by_cases vall : name = "labeled_strong_all_valid_headers"
  · subst name
    have function := queryFound
    simp [standaloneEverywhereProgramFunctions] at function
    subst query
    have result := standalone_everywhere_vall_query_models (n : Int) state.1 model.1
    constructor
    · simpa [standaloneEverywhereProgramCount, Int.toNat_natCast, a400123_native_export] using congrArg (fun v : Nat => (v : Int)) result.1
    · exact ⟨result.2, model.2⟩
  · by_cases block : name = "sese_all_valid_blocks"
    · subst name
      have function := queryFound
      simp [standaloneEverywhereProgramFunctions, List.lookup] at function
      subst query
      constructor
      · change ((standaloneEverywhereBlockCountTable n).getD n 0 : Int) = _
        rw [standalone_everywhere_block_count_table_getter n n (Nat.le_refl _)]
        simp [standaloneEverywhereProgramCount]
      · exact model
    · by_cases ret : name = "flat_plus_one_return"
      · subst name
        have function := queryFound
        simp [standaloneEverywhereProgramFunctions, List.lookup] at function
        subst query
        constructor
        · change ((standaloneEverywhereReturnCountTable n).getD n 0 : Int) = _
          rw [standalone_everywhere_return_count_table_getter n n (Nat.le_refl _)]
          simp [standaloneEverywhereProgramCount]
        · exact model
      · by_cases flat : name = "flat_everywhere_reducible"
        · subst name
          have size : offset = 1 := by simpa [standaloneEverywhereProgramOffsets, List.lookup] using offsetFound.symm
          have function := queryFound
          simp [standaloneEverywhereProgramFunctions, List.lookup] at function
          subst query
          have result := standalone_everywhere_flat_source_query_models n state.1 model.1
          constructor
          · rw [result.1]
            simp [standaloneEverywhereFlatExpected, show n ≠ 0 by omega,
              standaloneEverywhereProgramCount, flatGraphSeries]
          · exact ⟨result.2, model.2⟩
        · by_cases strong : name = "labeled_flat_strong"
          · subst name
            have size : offset = 1 := by simpa [standaloneEverywhereProgramOffsets, List.lookup] using offsetFound.symm
            have function := queryFound
            simp [standaloneEverywhereProgramFunctions, List.lookup] at function
            subst query
            have result := standalone_everywhere_flat_strong_query_models n (by omega) state.2 model.2
            constructor
            · simpa [standaloneEverywhereProgramCount] using result.1
            · exact ⟨model.1, result.2⟩
          · simp [standaloneEverywhereProgramOffsets, List.lookup,
              beq_eq_false_iff_ne.mpr vall, beq_eq_false_iff_ne.mpr block, beq_eq_false_iff_ne.mpr ret,
              beq_eq_false_iff_ne.mpr flat, beq_eq_false_iff_ne.mpr strong] at offsetFound

theorem standalone_everywhere_program_run_models (name : String) (offset : Nat)
    (query : Nat → StandaloneEverywhereProgramState → Int × StandaloneEverywhereProgramState)
    (offsetFound : standaloneEverywhereProgramOffsets.lookup name = some offset)
    (queryFound : standaloneEverywhereProgramFunctions.lookup name = some query)
    (indices : List Nat) (bounds : ∀ n ∈ indices, offset ≤ n)
    (state : StandaloneEverywhereProgramState) (model : StandaloneEverywhereProgramModels state) :
    (standaloneEverywhereProgramRun query indices state).1 = indices.map (standaloneEverywhereProgramCount name) ∧
      StandaloneEverywhereProgramModels (standaloneEverywhereProgramRun query indices state).2 := by
  induction indices generalizing state with
  | nil => exact ⟨rfl, model⟩
  | cons n indices ih =>
    have first := standalone_everywhere_program_callback_models name offset query offsetFound queryFound n
      (bounds n (by simp)) state model
    have later := ih (fun k member => bounds k (by simp [member])) (query n state).2 first.2
    constructor
    · change (query n state).1 :: (standaloneEverywhereProgramRun query indices (query n state).2).1 = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_everywhere_program_dictionary_domain (name : String) :
    (standaloneEverywhereProgramOffsets.lookup name).isSome =
      (standaloneEverywhereProgramFunctions.lookup name).isSome := by
  by_cases vall : name = "labeled_strong_all_valid_headers"
  · subst name; rfl
  · by_cases block : name = "sese_all_valid_blocks"
    · subst name; rfl
    · by_cases ret : name = "flat_plus_one_return"
      · subst name; rfl
      · by_cases flat : name = "flat_everywhere_reducible"
        · subst name; rfl
        · by_cases strong : name = "labeled_flat_strong"
          · subst name; rfl
          · simp [standaloneEverywhereProgramOffsets, standaloneEverywhereProgramFunctions, List.lookup,
              beq_eq_false_iff_ne.mpr vall, beq_eq_false_iff_ne.mpr block, beq_eq_false_iff_ne.mpr ret,
              beq_eq_false_iff_ne.mpr flat, beq_eq_false_iff_ne.mpr strong]

theorem standalone_everywhere_program_sequence_models (name : String) (nmax : Int)
    (state : StandaloneEverywhereProgramState) (model : StandaloneEverywhereProgramModels state) :
    (standaloneEverywhereProgramSequence name nmax state).map Prod.fst =
      standaloneEverywhereProgramExpected name nmax ∧
    ∀ values next, standaloneEverywhereProgramSequence name nmax state = .ok (values, next) →
      StandaloneEverywhereProgramModels next := by
  have domain := standalone_everywhere_program_dictionary_domain name
  cases offsetFound : standaloneEverywhereProgramOffsets.lookup name with
  | none =>
    simp only [offsetFound, Option.isSome_none] at domain
    cases queryFound : standaloneEverywhereProgramFunctions.lookup name with
    | none => simp [standaloneEverywhereProgramSequence, standaloneEverywhereProgramExpected, offsetFound, queryFound, Except.map]
    | some query => simp [queryFound] at domain
  | some offset =>
    cases queryFound : standaloneEverywhereProgramFunctions.lookup name with
    | none => simp [offsetFound, queryFound] at domain
    | some query =>
      by_cases short : nmax < (offset : Int)
      · simp only [standaloneEverywhereProgramSequence, standaloneEverywhereProgramExpected,
          offsetFound, queryFound, short, ite_true, Except.map]
        constructor
        · trivial
        · intro values next equal
          cases equal
          exact model
      · have result := standalone_everywhere_program_run_models name offset query offsetFound queryFound
          (List.range' offset (nmax.toNat + 1 - offset))
          (fun n member => by have small := List.mem_range'.mp member; omega) state model
        simp only [standaloneEverywhereProgramSequence, standaloneEverywhereProgramExpected,
          offsetFound, queryFound, short, ite_false, Except.map]
        constructor
        · rw [result.1]
        · intro values next equal
          have same := Except.ok.inj equal
          have nextSame : (standaloneEverywhereProgramRun query
              (List.range' offset (nmax.toNat + 1 - offset)) state).2 = next := congrArg Prod.snd same
          rw [← nextSame]
          exact result.2

theorem standalone_everywhere_program_empty_models :
    StandaloneEverywhereProgramModels (([], [], none), []) :=
  ⟨standalone_everywhere_flat_empty_models, standalone_everywhere_dag_empty_cache_models⟩

theorem standalone_everywhere_program_written_range (offset n : Nat) (nmax : Int)
    (nonempty : (offset : Int) ≤ nmax) :
    n ∈ List.range' offset (nmax.toNat + 1 - offset) ↔ offset ≤ n ∧ (n : Int) ≤ nmax := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, bound, same⟩
    simp only [Nat.one_mul] at same
    omega
  · intro bounds
    refine ⟨n - offset, ?_, ?_⟩ <;> omega

theorem standalone_everywhere_program_source_export (name : String) (nmax : Int) :
    (standaloneEverywhereProgramSequence name nmax (([], [], none), [])).map Prod.fst =
      standaloneEverywhereProgramExpected name nmax :=
  (standalone_everywhere_program_sequence_models name nmax (([], [], none), [])
    standalone_everywhere_program_empty_models).1

theorem standalone_everywhere_selector_vall (nmax : Int) :
    (standaloneEverywhereProgramSequence "labeled_strong_all_valid_headers" nmax (([], [], none), [])).map Prod.fst =
      if nmax < 1 then .ok [] else .ok ((List.range' 1 nmax.toNat).map
        (fun n => (A400123EntryNumber n : Int))) := by
  have count : standaloneEverywhereProgramCount "labeled_strong_all_valid_headers" = (fun n => (A400123EntryNumber n : Int)) := by
    funext n
    simp [standaloneEverywhereProgramCount]
  rw [standalone_everywhere_program_source_export]
  simp [standaloneEverywhereProgramExpected, standaloneEverywhereProgramOffsets,
    count]

theorem standalone_everywhere_selector_blocks (nmax : Int) :
    (standaloneEverywhereProgramSequence "sese_all_valid_blocks" nmax (([], [], none), [])).map Prod.fst =
      if nmax < 1 then .ok [] else .ok ((List.range' 1 nmax.toNat).map
        (fun n => (A400559EntryNumber n : Int))) := by
  have count : standaloneEverywhereProgramCount "sese_all_valid_blocks" = (fun n => (A400559EntryNumber n : Int)) := by
    funext n
    simp [standaloneEverywhereProgramCount]
  rw [standalone_everywhere_program_source_export]
  simp [standaloneEverywhereProgramExpected, standaloneEverywhereProgramOffsets, List.lookup,
    count]

theorem standalone_everywhere_selector_returns (nmax : Int) :
    (standaloneEverywhereProgramSequence "flat_plus_one_return" nmax (([], [], none), [])).map Prod.fst =
      if nmax < 0 then .ok [] else .ok ((List.range' 0 (nmax.toNat + 1)).map
        (fun n => (A400124EntryNumber n : Int))) := by
  have count : standaloneEverywhereProgramCount "flat_plus_one_return" = (fun n => (A400124EntryNumber n : Int)) := by
    funext n
    simp [standaloneEverywhereProgramCount]
  rw [standalone_everywhere_program_source_export]
  simp [standaloneEverywhereProgramExpected, standaloneEverywhereProgramOffsets, List.lookup,
    count]

theorem standalone_everywhere_selector_flat (nmax : Int) :
    (standaloneEverywhereProgramSequence "flat_everywhere_reducible" nmax (([], [], none), [])).map Prod.fst =
      if nmax < 1 then .ok [] else .ok ((List.range' 1 nmax.toNat).map
        (fun n => (FlatNumber n : Int))) := by
  have count : standaloneEverywhereProgramCount "flat_everywhere_reducible" = (fun n => (FlatNumber n : Int)) := by
    funext n
    simp [standaloneEverywhereProgramCount]
  rw [standalone_everywhere_program_source_export]
  simp [standaloneEverywhereProgramExpected, standaloneEverywhereProgramOffsets, List.lookup,
    count]

theorem standalone_everywhere_selector_flat_strong (nmax : Int) :
    (standaloneEverywhereProgramSequence "labeled_flat_strong" nmax (([], [], none), [])).map Prod.fst =
      if nmax < 1 then .ok [] else .ok ((List.range' 1 nmax.toNat).map
        (fun n => (FlatStrongNumber n : Int))) := by
  have count : standaloneEverywhereProgramCount "labeled_flat_strong" = (fun n => (FlatStrongNumber n : Int)) := by
    funext n
    simp [standaloneEverywhereProgramCount]
  rw [standalone_everywhere_program_source_export]
  simp [standaloneEverywhereProgramExpected, standaloneEverywhereProgramOffsets, List.lookup,
    count]

theorem standalone_everywhere_selector_unknown (name : String)
    (unknown : standaloneEverywhereProgramOffsets.lookup name = none) (nmax : Int)
    (state : StandaloneEverywhereProgramState) :
    standaloneEverywhereProgramSequence name nmax state =
      .error ("unknown everywhere-reducible sequence: " ++ name) := by
  simp only [standaloneEverywhereProgramSequence, unknown]

end ReducibleFlow.Formal

