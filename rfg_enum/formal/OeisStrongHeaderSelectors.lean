module
public import OeisStrongHeaderCoreAdapter

@[expose] public section

/-! The two literal valid_header_sequence dictionary entries, including
integer bounds below their offsets. None denotes an unproved dictionary
slice, not the source's unknown-name exception or any other family. -/
namespace ReducibleFlow.Formal

def OeisStrongSomeHeaderKey : String := "labeled_strong_some_valid_header"
def OeisStrongTwoHeadersKey : String := "labeled_strong_two_valid_headers"
def OeisStrongSomeHeaderName : String :=
  "Number of strongly connected digraphs on n labeled nodes that are reducible as a flow graph rooted at some node."
def OeisStrongTwoHeadersName : String :=
  "Number of strongly connected digraphs on n labeled nodes that are reducible as a flow graph rooted at node 1 and also rooted at node 2."
def OeisStrongSomeHeaderOffset : Nat := 1
def OeisStrongTwoHeadersOffset : Nat := 2

def oeisStrongSomeHeaderIntegerSequence (nmax : Int) (caches : StandaloneValidHeaderStrongSomeCaches) :
    List Int × StandaloneValidHeaderStrongSomeCaches :=
  if nmax < 1 then ([], caches) else oeisStrongSomeHeaderSequence nmax.toNat caches

def oeisStrongTwoHeadersIntegerSequence (nmax : Int) (caches : StandaloneValidHeaderStrongSomeCaches) :
    List Int × StandaloneValidHeaderStrongSomeCaches :=
  if nmax < 2 then ([], caches) else oeisStrongTwoHeadersSequence nmax.toNat caches

def oeisStrongHeaderSelectorSlice (key : String) (nmax : Int) (caches : StandaloneValidHeaderStrongSomeCaches) :
    Option (List Int × StandaloneValidHeaderStrongSomeCaches) :=
  if key = OeisStrongSomeHeaderKey then some (oeisStrongSomeHeaderIntegerSequence nmax caches) else
  if key = OeisStrongTwoHeadersKey then some (oeisStrongTwoHeadersIntegerSequence nmax caches) else none

theorem oeis_strong_some_literal_selector (nmax : Int) (caches : StandaloneValidHeaderStrongSomeCaches) :
    oeisStrongHeaderSelectorSlice "labeled_strong_some_valid_header" nmax caches =
      some (oeisStrongSomeHeaderIntegerSequence nmax caches) := by
  rw [oeisStrongHeaderSelectorSlice, OeisStrongSomeHeaderKey, ite_eq_left rfl]

theorem oeis_strong_two_literal_selector (nmax : Int) (caches : StandaloneValidHeaderStrongSomeCaches) :
    oeisStrongHeaderSelectorSlice "labeled_strong_two_valid_headers" nmax caches =
      some (oeisStrongTwoHeadersIntegerSequence nmax caches) := by
  rw [oeisStrongHeaderSelectorSlice, OeisStrongSomeHeaderKey, OeisStrongTwoHeadersKey, ite_eq_right (by decide), ite_eq_left rfl]

theorem oeis_strong_some_integer_sequence_models (nmax : Int) (caches : StandaloneValidHeaderStrongSomeCaches)
    (models : StandaloneValidHeaderStrongSomeCachesModels caches) :
    (oeisStrongSomeHeaderIntegerSequence nmax caches).fst =
        (List.range' 1 nmax.toNat).map (fun n => (OeisStrongSomeHeaderNumber n : Int)) ∧
      StandaloneValidHeaderStrongSomeCachesModels (oeisStrongSomeHeaderIntegerSequence nmax caches).snd := by
  by_cases small : nmax < 1
  · rw [oeisStrongSomeHeaderIntegerSequence, ite_eq_left small]
    have zero : nmax.toNat = 0 := by omega
    rw [zero, List.range'_zero, List.map_nil]
    exact ⟨rfl, models⟩
  · rw [oeisStrongSomeHeaderIntegerSequence, ite_eq_right small]
    exact oeis_strong_some_sequence_models _ caches models

theorem oeis_strong_two_integer_sequence_models (nmax : Int) (caches : StandaloneValidHeaderStrongSomeCaches)
    (models : StandaloneValidHeaderStrongSomeCachesModels caches) :
    (oeisStrongTwoHeadersIntegerSequence nmax caches).fst =
        (List.range' 2 (nmax.toNat - 1)).map (fun n => (OeisStrongTwoHeadersNumber n : Int)) ∧
      StandaloneValidHeaderStrongSomeCachesModels (oeisStrongTwoHeadersIntegerSequence nmax caches).snd := by
  by_cases small : nmax < 2
  · rw [oeisStrongTwoHeadersIntegerSequence, ite_eq_left small]
    have zero : nmax.toNat - 1 = 0 := by omega
    rw [zero, List.range'_zero, List.map_nil]
    exact ⟨rfl, models⟩
  · rw [oeisStrongTwoHeadersIntegerSequence, ite_eq_right small]
    exact oeis_strong_two_sequence_models _ caches models

theorem oeis_strong_some_integer_inclusive_range (nmax : Int) (n : Nat) :
    n ∈ List.range' OeisStrongSomeHeaderOffset nmax.toNat ↔ 1 ≤ n ∧ (n : Int) ≤ nmax := by
  rw [OeisStrongSomeHeaderOffset, List.mem_range']
  constructor
  · rintro ⟨i, inside, same⟩
    omega
  · intro bounds
    exact ⟨n - 1, by omega, by omega⟩

theorem oeis_strong_two_integer_inclusive_range (nmax : Int) (n : Nat) :
    n ∈ List.range' OeisStrongTwoHeadersOffset (nmax.toNat - 1) ↔ 2 ≤ n ∧ (n : Int) ≤ nmax := by
  rw [OeisStrongTwoHeadersOffset, List.mem_range']
  constructor
  · rintro ⟨i, inside, same⟩
    omega
  · intro bounds
    exact ⟨n - 2, by omega, by omega⟩

theorem oeis_strong_some_selector_native_table (nmax : Int) :
    (oeisStrongSomeHeaderIntegerSequence nmax ([], [], [], [], [], [], [], [])).fst =
      OeisStrongSomeHeaderNativeTable nmax.toNat :=
  (oeis_strong_some_integer_sequence_models nmax _ standalone_valid_header_strong_some_caches_empty_models).1.trans
    (oeis_strong_some_complete_native_table _).symm

theorem oeis_strong_two_selector_native_table (nmax : Int) :
    (oeisStrongTwoHeadersIntegerSequence nmax ([], [], [], [], [], [], [], [])).fst =
      OeisStrongTwoHeadersNativeTable nmax.toNat :=
  (oeis_strong_two_integer_sequence_models nmax _ standalone_valid_header_strong_some_caches_empty_models).1.trans
    (oeis_strong_two_complete_native_table _).symm

end ReducibleFlow.Formal

