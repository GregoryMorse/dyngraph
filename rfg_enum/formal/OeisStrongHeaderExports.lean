module
public import OeisStrongHeaderFamilies

@[expose] public section

/-! Actual cached public callbacks and their inclusive positive-offset
selector loops. Counts are literal families; empty/error programme
conventions stay outside those positive entry ranges. -/
namespace ReducibleFlow.Formal

def oeisStrongHeaderRead : Except Nat (Option Int) → Int
  | .error _ => 0
  | .ok value => value.getD 0

def OeisStrongSomeHeaderNative (n : Nat) : Int :=
  (standaloneValidHeaderStrongSomeCachedQuery n ([], [], [], [], [], [], [], [])).fst.getD 0

def OeisStrongTwoHeadersNative (n : Nat) : Int :=
  oeisStrongHeaderRead (standaloneValidHeaderStrongTwoFrontend n ([], [], [], [], [], [], [], [])).fst

theorem oeis_strong_some_query_literal (n : Nat) (positive : 0 < n)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : StandaloneValidHeaderStrongSomeCachesModels caches) :
    (standaloneValidHeaderStrongSomeCachedQuery n caches).fst = some (OeisStrongSomeHeaderNumber n : Int) := by
  rw [oeis_strong_some_literal_count]
  exact standalone_valid_header_strong_some_cached_query_literal_positive n positive caches models

theorem oeis_strong_two_query_literal (n : Nat) (size : 2 ≤ n)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : StandaloneValidHeaderStrongSomeCachesModels caches) :
    (standaloneValidHeaderStrongTwoFrontend n caches).fst = .ok (some (OeisStrongTwoHeadersNumber n : Int)) := by
  rw [oeis_strong_two_literal_count, (standalone_valid_header_strong_two_frontend_models n caches models).1,
    ite_eq_right (by omega)]

theorem oeis_strong_some_native_export (n : Nat) (positive : 0 < n) :
    OeisStrongSomeHeaderNative n = (OeisStrongSomeHeaderNumber n : Int) := by
  rw [OeisStrongSomeHeaderNative, oeis_strong_some_query_literal n positive _ standalone_valid_header_strong_some_caches_empty_models]
  rfl

theorem oeis_strong_two_native_export (n : Nat) (size : 2 ≤ n) :
    OeisStrongTwoHeadersNative n = (OeisStrongTwoHeadersNumber n : Int) := by
  rw [OeisStrongTwoHeadersNative, oeis_strong_two_query_literal n size _ standalone_valid_header_strong_some_caches_empty_models]
  rfl

def oeisStrongSomeHeaderSequence (nmax : Nat) (caches : StandaloneValidHeaderStrongSomeCaches) :
    List Int × StandaloneValidHeaderStrongSomeCaches :=
  let result := standaloneValidHeaderStrongFrontendRequests
    ((List.range' 1 nmax).map StandaloneValidHeaderStrongFrontendRequest.some) caches
  (result.fst.map oeisStrongHeaderRead, result.snd)

def oeisStrongTwoHeadersSequence (nmax : Nat) (caches : StandaloneValidHeaderStrongSomeCaches) :
    List Int × StandaloneValidHeaderStrongSomeCaches :=
  let result := standaloneValidHeaderStrongFrontendRequests
    ((List.range' 2 (nmax - 1)).map StandaloneValidHeaderStrongFrontendRequest.two) caches
  (result.fst.map oeisStrongHeaderRead, result.snd)

theorem oeis_strong_some_sequence_models (nmax : Nat) (caches : StandaloneValidHeaderStrongSomeCaches)
    (models : StandaloneValidHeaderStrongSomeCachesModels caches) :
    (oeisStrongSomeHeaderSequence nmax caches).fst =
        (List.range' 1 nmax).map (fun n => (OeisStrongSomeHeaderNumber n : Int)) ∧
      StandaloneValidHeaderStrongSomeCachesModels (oeisStrongSomeHeaderSequence nmax caches).snd := by
  have result := standalone_valid_header_strong_frontend_requests_models
    ((List.range' 1 nmax).map StandaloneValidHeaderStrongFrontendRequest.some) caches models
  constructor
  · change (standaloneValidHeaderStrongFrontendRequests _ caches).fst.map oeisStrongHeaderRead = _
    rw [result.1, List.map_map, List.map_map]
    apply List.map_congr_left
    intro n member
    have positive : 0 < n := by
      have bounds := List.mem_range'.mp member
      omega
    simp only [Function.comp_def, standaloneValidHeaderStrongFrontendValue, oeisStrongHeaderRead, Option.getD_some]
    rw [standaloneValidHeaderStrongSomePublicValue, ite_eq_right (by omega), oeis_strong_some_literal_count]
  · exact result.2

theorem oeis_strong_two_sequence_models (nmax : Nat) (caches : StandaloneValidHeaderStrongSomeCaches)
    (models : StandaloneValidHeaderStrongSomeCachesModels caches) :
    (oeisStrongTwoHeadersSequence nmax caches).fst =
        (List.range' 2 (nmax - 1)).map (fun n => (OeisStrongTwoHeadersNumber n : Int)) ∧
      StandaloneValidHeaderStrongSomeCachesModels (oeisStrongTwoHeadersSequence nmax caches).snd := by
  have result := standalone_valid_header_strong_frontend_requests_models
    ((List.range' 2 (nmax - 1)).map StandaloneValidHeaderStrongFrontendRequest.two) caches models
  constructor
  · change (standaloneValidHeaderStrongFrontendRequests _ caches).fst.map oeisStrongHeaderRead = _
    rw [result.1, List.map_map, List.map_map]
    apply List.map_congr_left
    intro n member
    have size : 2 ≤ n := by
      have bounds := List.mem_range'.mp member
      omega
    simp only [Function.comp_def, standaloneValidHeaderStrongFrontendValue, ite_eq_right (show ¬ n < 2 by omega),
      oeisStrongHeaderRead, Option.getD_some]
    rw [oeis_strong_two_literal_count]
  · exact result.2

def OeisStrongSomeHeaderNativeTable (nmax : Nat) : List Int :=
  (oeisStrongSomeHeaderSequence nmax ([], [], [], [], [], [], [], [])).fst

def OeisStrongTwoHeadersNativeTable (nmax : Nat) : List Int :=
  (oeisStrongTwoHeadersSequence nmax ([], [], [], [], [], [], [], [])).fst

theorem oeis_strong_some_complete_native_table (nmax : Nat) :
    OeisStrongSomeHeaderNativeTable nmax =
      (List.range' 1 nmax).map (fun n => (OeisStrongSomeHeaderNumber n : Int)) :=
  (oeis_strong_some_sequence_models nmax _ standalone_valid_header_strong_some_caches_empty_models).1

theorem oeis_strong_two_complete_native_table (nmax : Nat) :
    OeisStrongTwoHeadersNativeTable nmax =
      (List.range' 2 (nmax - 1)).map (fun n => (OeisStrongTwoHeadersNumber n : Int)) :=
  (oeis_strong_two_sequence_models nmax _ standalone_valid_header_strong_some_caches_empty_models).1

theorem oeis_strong_some_native_table_length (nmax : Nat) : (OeisStrongSomeHeaderNativeTable nmax).length = nmax := by
  rw [oeis_strong_some_complete_native_table, List.length_map, List.length_range']

theorem oeis_strong_two_native_table_length (nmax : Nat) : (OeisStrongTwoHeadersNativeTable nmax).length = nmax - 1 := by
  rw [oeis_strong_two_complete_native_table, List.length_map, List.length_range']

theorem oeis_strong_some_native_table_getter (nmax i : Nat) (within : i < nmax) :
    (OeisStrongSomeHeaderNativeTable nmax).getD i 0 = (OeisStrongSomeHeaderNumber (i + 1) : Int) := by
  rw [oeis_strong_some_complete_native_table, ← List.getElem_eq_getD (h := by simp only [List.length_map, List.length_range']; exact within),
    List.getElem_map, List.getElem_range']
  simp only [Nat.one_mul, Nat.add_comm 1]

theorem oeis_strong_two_native_table_getter (nmax i : Nat) (within : i < nmax - 1) :
    (OeisStrongTwoHeadersNativeTable nmax).getD i 0 = (OeisStrongTwoHeadersNumber (i + 2) : Int) := by
  rw [oeis_strong_two_complete_native_table, ← List.getElem_eq_getD (h := by simp only [List.length_map, List.length_range']; exact within),
    List.getElem_map, List.getElem_range']
  simp only [Nat.one_mul, Nat.add_comm 2]

theorem oeis_strong_some_native_table_default (nmax i : Nat) (outside : nmax ≤ i) :
    (OeisStrongSomeHeaderNativeTable nmax).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [oeis_strong_some_native_table_length]; exact outside)]
  rfl

theorem oeis_strong_two_native_table_default (nmax i : Nat) (outside : nmax - 1 ≤ i) :
    (OeisStrongTwoHeadersNativeTable nmax).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [oeis_strong_two_native_table_length]; exact outside)]
  rfl

theorem oeis_strong_two_below_offset_empty (nmax : Nat) (small : nmax < 2)
    (caches : StandaloneValidHeaderStrongSomeCaches) : oeisStrongTwoHeadersSequence nmax caches = ([], caches) := by
  have zero : nmax - 1 = 0 := by omega
  simp only [oeisStrongTwoHeadersSequence, zero, List.range'_zero, List.map_nil, standaloneValidHeaderStrongFrontendRequests]

theorem oeis_strong_some_below_offset_empty (caches : StandaloneValidHeaderStrongSomeCaches) :
    oeisStrongSomeHeaderSequence 0 caches = ([], caches) := rfl

end ReducibleFlow.Formal

