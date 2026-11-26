module
public import OeisLabeledElectionFamilies

@[expose] public section

/-! Exact literal SOME/EVERY source-core callbacks and positive-offset
public selector slices. All six actual names remain in the offset domain;
None means a known unproved slice, never the source unknown-name error. -/
namespace ReducibleFlow.Formal

def oeisLabeledElectionModeString : ElectionMode → String
  | .some => "some"
  | .every => "every"

theorem oeis_labeled_election_mode_parse (mode : ElectionMode) :
    standaloneValidHeaderElectionParseMode (oeisLabeledElectionModeString mode) = some mode := by
  cases mode <;> rfl

theorem oeis_labeled_election_expected_literal (mode : ElectionMode) (n : Nat) :
    standaloneValidHeaderElectionRawExpected (n : Int) (oeisLabeledElectionModeString mode) = .ok (OeisLabeledElectionNumber mode n : Int) := by
  by_cases empty : n = 0
  · subst n
    rw [standaloneValidHeaderElectionRawExpected, ite_eq_left (show ((0 : Nat) : Int) = 0 from rfl), oeis_labeled_election_literal_empty]
    rfl
  · rw [standaloneValidHeaderElectionRawExpected, ite_eq_right (by exact_mod_cast empty), oeis_labeled_election_mode_parse]
    dsimp only
    rw [ite_eq_right (show ¬ (n : Int) < 0 by omega), Int.toNat_natCast, oeis_labeled_election_literal_count]

theorem oeis_labeled_election_query_literal (mode : ElectionMode) (n : Nat)
    (caches : StandaloneValidHeaderElectionCountCaches) (models : StandaloneValidHeaderElectionCountCachesModels caches) :
    (standaloneValidHeaderElectionCountQuery (n : Int) (oeisLabeledElectionModeString mode) caches).fst =
      .ok (OeisLabeledElectionNumber mode n : Int) :=
  (standalone_valid_header_election_count_query_models (n : Int) _ caches models).1.trans
    (oeis_labeled_election_expected_literal mode n)

def OeisLabeledElectionNative (mode : ElectionMode) (n : Nat) : Int :=
  (standaloneValidHeaderElectionCountQuery (n : Int) (oeisLabeledElectionModeString mode) standaloneValidHeaderElectionCountInitial).fst.toOption.getD 0

theorem oeis_labeled_election_native_export (mode : ElectionMode) (n : Nat) :
    OeisLabeledElectionNative mode n = (OeisLabeledElectionNumber mode n : Int) := by
  rw [OeisLabeledElectionNative, oeis_labeled_election_query_literal mode n _ standalone_valid_header_election_count_initial_models]
  rfl

def oeisLabeledElectionSequence (mode : ElectionMode) (nmax : Nat) (caches : StandaloneValidHeaderElectionCountCaches) :
    List Int × StandaloneValidHeaderElectionCountCaches :=
  let result := standaloneValidHeaderElectionCountRequests
    ((List.range' 1 nmax).map (fun (n : Nat) => ((n : Int), oeisLabeledElectionModeString mode))) caches
  (result.fst.map (fun value => value.toOption.getD 0), result.snd)

theorem oeis_labeled_election_sequence_models (mode : ElectionMode) (nmax : Nat)
    (caches : StandaloneValidHeaderElectionCountCaches) (models : StandaloneValidHeaderElectionCountCachesModels caches) :
    (oeisLabeledElectionSequence mode nmax caches).fst =
        (List.range' 1 nmax).map (fun n => (OeisLabeledElectionNumber mode n : Int)) ∧
      StandaloneValidHeaderElectionCountCachesModels (oeisLabeledElectionSequence mode nmax caches).snd := by
  have result := standalone_valid_header_election_count_requests_models
    ((List.range' 1 nmax).map (fun (n : Nat) => ((n : Int), oeisLabeledElectionModeString mode))) caches models
  constructor
  · change (standaloneValidHeaderElectionCountRequests _ caches).fst.map _ = _
    rw [result.1, List.map_map, List.map_map]
    apply List.map_congr_left
    intro n _
    simp only [Function.comp_def, oeis_labeled_election_expected_literal]
    rfl
  · exact result.2

def OeisLabeledElectionNativeTable (mode : ElectionMode) (nmax : Nat) : List Int :=
  (oeisLabeledElectionSequence mode nmax standaloneValidHeaderElectionCountInitial).fst

theorem oeis_labeled_election_complete_native_table (mode : ElectionMode) (nmax : Nat) :
    OeisLabeledElectionNativeTable mode nmax = (List.range' 1 nmax).map (fun n => (OeisLabeledElectionNumber mode n : Int)) :=
  (oeis_labeled_election_sequence_models mode nmax _ standalone_valid_header_election_count_initial_models).1

theorem oeis_labeled_election_native_table_length (mode : ElectionMode) (nmax : Nat) :
    (OeisLabeledElectionNativeTable mode nmax).length = nmax := by
  rw [oeis_labeled_election_complete_native_table, List.length_map, List.length_range']

theorem oeis_labeled_election_native_table_getter (mode : ElectionMode) (nmax i : Nat) (within : i < nmax) :
    (OeisLabeledElectionNativeTable mode nmax).getD i 0 = (OeisLabeledElectionNumber mode (i + 1) : Int) := by
  rw [oeis_labeled_election_complete_native_table,
    ← List.getElem_eq_getD (h := by simp only [List.length_map, List.length_range']; exact within),
    List.getElem_map, List.getElem_range']
  simp only [Nat.one_mul, Nat.add_comm 1]

theorem oeis_labeled_election_native_table_default (mode : ElectionMode) (nmax i : Nat) (outside : nmax ≤ i) :
    (OeisLabeledElectionNativeTable mode nmax).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [oeis_labeled_election_native_table_length]; exact outside)]
  rfl

def OeisLabeledElectionSomeKey : String := "labeled_reducible_digraphs_some"
def OeisLabeledElectionEveryKey : String := "labeled_reducible_digraphs_every"
def OeisLabeledElectionSomeName : String :=
  "Number of digraphs on n labeled nodes that are reducible for some election of source-SCC headers: some choice of one node per source SCC makes the virtual-rooted flow graph reducible."
def OeisLabeledElectionEveryName : String :=
  "Number of digraphs on n labeled nodes that are reducible for every election of source-SCC headers: each choice of one node per source SCC makes the virtual-rooted flow graph reducible."
def OeisLabeledElectionOffset : Nat := 1

def standaloneValidHeaderSourceOffsets : List (String × Nat) :=
  [("labeled_reducible_digraphs_some", 1), ("labeled_reducible_digraphs_every", 1),
    ("labeled_strong_some_valid_header", 1), ("labeled_strong_no_valid_header", 1),
    ("labeled_strong_two_valid_headers", 2), ("labeled_reducible_selfcores", 2)]

def oeisLabeledElectionIntegerSequence (mode : ElectionMode) (nmax : Int) (caches : StandaloneValidHeaderElectionCountCaches) :
    List Int × StandaloneValidHeaderElectionCountCaches :=
  if nmax < 1 then ([], caches) else oeisLabeledElectionSequence mode nmax.toNat caches

/-- This projection exposes the two proved dictionary entries and genuine
unknown-name error. Other FOUR known names are explicitly unproved here. -/
def oeisLabeledElectionSelectorSlice (name : String) (nmax : Int) (caches : StandaloneValidHeaderElectionCountCaches) :
    Option (Except String (List Int × StandaloneValidHeaderElectionCountCaches)) :=
  match standaloneValidHeaderSourceOffsets.lookup name with
  | none => some (.error ("unknown valid-header sequence: " ++ name))
  | some _ =>
    if name = OeisLabeledElectionSomeKey then some (.ok (oeisLabeledElectionIntegerSequence .some nmax caches)) else
    if name = OeisLabeledElectionEveryKey then some (.ok (oeisLabeledElectionIntegerSequence .every nmax caches)) else none

theorem oeis_labeled_election_integer_sequence_models (mode : ElectionMode) (nmax : Int)
    (caches : StandaloneValidHeaderElectionCountCaches) (models : StandaloneValidHeaderElectionCountCachesModels caches) :
    (oeisLabeledElectionIntegerSequence mode nmax caches).fst = (List.range' 1 nmax.toNat).map (fun n => (OeisLabeledElectionNumber mode n : Int)) ∧
      StandaloneValidHeaderElectionCountCachesModels (oeisLabeledElectionIntegerSequence mode nmax caches).snd := by
  by_cases small : nmax < 1
  · rw [oeisLabeledElectionIntegerSequence, ite_eq_left small]
    have zero : nmax.toNat = 0 := by omega
    rw [zero, List.range'_zero, List.map_nil]
    exact ⟨rfl, models⟩
  · rw [oeisLabeledElectionIntegerSequence, ite_eq_right small]
    exact oeis_labeled_election_sequence_models _ _ caches models

theorem oeis_labeled_election_some_literal_selector (nmax : Int) (caches : StandaloneValidHeaderElectionCountCaches) :
    oeisLabeledElectionSelectorSlice "labeled_reducible_digraphs_some" nmax caches =
      some (.ok (oeisLabeledElectionIntegerSequence .some nmax caches)) := by
  rw [oeisLabeledElectionSelectorSlice, standaloneValidHeaderSourceOffsets]
  rfl

theorem oeis_labeled_election_every_literal_selector (nmax : Int) (caches : StandaloneValidHeaderElectionCountCaches) :
    oeisLabeledElectionSelectorSlice "labeled_reducible_digraphs_every" nmax caches =
      some (.ok (oeisLabeledElectionIntegerSequence .every nmax caches)) := by
  rw [oeisLabeledElectionSelectorSlice, standaloneValidHeaderSourceOffsets]
  rfl

theorem oeis_labeled_election_unknown_name (name : String) (unknown : standaloneValidHeaderSourceOffsets.lookup name = none)
    (nmax : Int) (caches : StandaloneValidHeaderElectionCountCaches) :
    oeisLabeledElectionSelectorSlice name nmax caches = some (.error ("unknown valid-header sequence: " ++ name)) := by
  rw [oeisLabeledElectionSelectorSlice, unknown]

theorem oeis_labeled_election_integer_inclusive_range (nmax : Int) (n : Nat) :
    n ∈ List.range' OeisLabeledElectionOffset nmax.toNat ↔ 1 ≤ n ∧ (n : Int) ≤ nmax := by
  rw [OeisLabeledElectionOffset, List.mem_range']
  constructor
  · rintro ⟨i, within, same⟩; omega
  · intro bounds; exact ⟨n - 1, by omega, by omega⟩

theorem oeis_labeled_election_below_offset_no_queries (mode : ElectionMode) (nmax : Int) (small : nmax < 1)
    (caches : StandaloneValidHeaderElectionCountCaches) : oeisLabeledElectionIntegerSequence mode nmax caches = ([], caches) := by
  rw [oeisLabeledElectionIntegerSequence, ite_eq_left small]

end ReducibleFlow.Formal

