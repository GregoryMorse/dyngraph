module
public import StandaloneValidHeaderNoStrongHistory

@[expose] public section

/-! Exact literal NO-header source/core callback, positive offset1 native
query, ALL inclusive selector tables/getters/defaults and integer bounds.
The full graph count at0 is1; raw callback0 is explicitly0, not exported. -/
namespace ReducibleFlow.Formal

def OeisStrongNoHeaderNative (n : Nat) : Int :=
  (standaloneValidHeaderNoStrongQuery n (([], [], []), ([], [], [], [], [], [], [], []))).fst.getD 0

theorem oeis_strong_no_native_export (n : Nat) (positive : 0 < n) :
    OeisStrongNoHeaderNative n = (OeisStrongNoHeaderNumber n : Int) := by
  rw [OeisStrongNoHeaderNative, standalone_valid_header_no_strong_positive_literal n positive _ standalone_valid_header_no_strong_empty_models]
  rfl

theorem oeis_strong_no_core_native_export (n : Nat) (positive : 0 < n) :
    OeisStrongNoHeaderNative n = robinsonStrongEvaluate n - OeisStrongSomeHeaderNative n := by
  rw [OeisStrongNoHeaderNative,
    standalone_valid_header_no_strong_positive_signed_native n positive _ standalone_valid_header_no_strong_empty_models]
  rfl

def oeisStrongNoHeaderSequence (nmax : Nat) (caches : StandaloneValidHeaderNoStrongCaches) :
    List Int × StandaloneValidHeaderNoStrongCaches :=
  let result := standaloneValidHeaderNoStrongRequests (List.range' 1 nmax) caches
  (result.fst.map (fun value => value.getD 0), result.snd)

theorem oeis_strong_no_sequence_models (nmax : Nat) (caches : StandaloneValidHeaderNoStrongCaches)
    (models : StandaloneValidHeaderNoStrongModels caches) :
    (oeisStrongNoHeaderSequence nmax caches).fst =
        (List.range' 1 nmax).map (fun n => (OeisStrongNoHeaderNumber n : Int)) ∧
      StandaloneValidHeaderNoStrongModels (oeisStrongNoHeaderSequence nmax caches).snd := by
  have result := standalone_valid_header_no_strong_requests_models (List.range' 1 nmax) caches models
  constructor
  · change (standaloneValidHeaderNoStrongRequests _ caches).fst.map (fun value => value.getD 0) = _
    rw [result.1, List.map_map]
    apply List.map_congr_left
    intro n member
    have bounds := List.mem_range'.mp member
    simp only [Function.comp_def, Option.getD_some]
    rw [standaloneValidHeaderNoStrongValue, standaloneValidHeaderStrongRobinsonValue,
      standaloneValidHeaderStrongSomePublicValue, ite_eq_right (by omega), ← oeis_strong_no_signed_count]
  · exact result.2

def OeisStrongNoHeaderNativeTable (nmax : Nat) : List Int :=
  (oeisStrongNoHeaderSequence nmax (([], [], []), ([], [], [], [], [], [], [], []))).fst

theorem oeis_strong_no_complete_native_table (nmax : Nat) :
    OeisStrongNoHeaderNativeTable nmax = (List.range' 1 nmax).map (fun n => (OeisStrongNoHeaderNumber n : Int)) :=
  (oeis_strong_no_sequence_models nmax _ standalone_valid_header_no_strong_empty_models).1

theorem oeis_strong_no_native_table_length (nmax : Nat) : (OeisStrongNoHeaderNativeTable nmax).length = nmax := by
  rw [oeis_strong_no_complete_native_table, List.length_map, List.length_range']

theorem oeis_strong_no_native_table_getter (nmax i : Nat) (within : i < nmax) :
    (OeisStrongNoHeaderNativeTable nmax).getD i 0 = (OeisStrongNoHeaderNumber (i + 1) : Int) := by
  rw [oeis_strong_no_complete_native_table,
    ← List.getElem_eq_getD (h := by simp only [List.length_map, List.length_range']; exact within),
    List.getElem_map, List.getElem_range']
  simp only [Nat.one_mul, Nat.add_comm 1]

theorem oeis_strong_no_native_table_default (nmax i : Nat) (outside : nmax ≤ i) :
    (OeisStrongNoHeaderNativeTable nmax).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [oeis_strong_no_native_table_length]; exact outside)]
  rfl

def OeisStrongNoHeaderKey : String := "labeled_strong_no_valid_header"
def OeisStrongNoHeaderName : String :=
  "Number of strongly connected digraphs on n labeled nodes that are reducible as a flow graph rooted at no node."
def OeisStrongNoHeaderOffset : Nat := 1

def oeisStrongNoHeaderIntegerSequence (nmax : Int) (caches : StandaloneValidHeaderNoStrongCaches) :
    List Int × StandaloneValidHeaderNoStrongCaches :=
  if nmax < 1 then ([], caches) else oeisStrongNoHeaderSequence nmax.toNat caches

def oeisStrongNoHeaderSelectorSlice (key : String) (nmax : Int) (caches : StandaloneValidHeaderNoStrongCaches) :
    Option (List Int × StandaloneValidHeaderNoStrongCaches) :=
  if key = OeisStrongNoHeaderKey then some (oeisStrongNoHeaderIntegerSequence nmax caches) else none

theorem oeis_strong_no_literal_selector (nmax : Int) (caches : StandaloneValidHeaderNoStrongCaches) :
    oeisStrongNoHeaderSelectorSlice "labeled_strong_no_valid_header" nmax caches =
      some (oeisStrongNoHeaderIntegerSequence nmax caches) := by
  rw [oeisStrongNoHeaderSelectorSlice, OeisStrongNoHeaderKey, ite_eq_left rfl]

theorem oeis_strong_no_integer_sequence_models (nmax : Int) (caches : StandaloneValidHeaderNoStrongCaches)
    (models : StandaloneValidHeaderNoStrongModels caches) :
    (oeisStrongNoHeaderIntegerSequence nmax caches).fst =
        (List.range' 1 nmax.toNat).map (fun n => (OeisStrongNoHeaderNumber n : Int)) ∧
      StandaloneValidHeaderNoStrongModels (oeisStrongNoHeaderIntegerSequence nmax caches).snd := by
  by_cases small : nmax < 1
  · rw [oeisStrongNoHeaderIntegerSequence, ite_eq_left small]
    have zero : nmax.toNat = 0 := by omega
    rw [zero, List.range'_zero, List.map_nil]
    exact ⟨rfl, models⟩
  · rw [oeisStrongNoHeaderIntegerSequence, ite_eq_right small]
    exact oeis_strong_no_sequence_models _ caches models

theorem oeis_strong_no_integer_inclusive_range (nmax : Int) (n : Nat) :
    n ∈ List.range' OeisStrongNoHeaderOffset nmax.toNat ↔ 1 ≤ n ∧ (n : Int) ≤ nmax := by
  rw [OeisStrongNoHeaderOffset, List.mem_range']
  constructor
  · rintro ⟨i, inside, same⟩; omega
  · intro bounds; exact ⟨n - 1, by omega, by omega⟩

theorem oeis_strong_no_selector_native_table (nmax : Int) :
    (oeisStrongNoHeaderIntegerSequence nmax (([], [], []), ([], [], [], [], [], [], [], []))).fst =
      OeisStrongNoHeaderNativeTable nmax.toNat :=
  (oeis_strong_no_integer_sequence_models nmax _ standalone_valid_header_no_strong_empty_models).1.trans
    (oeis_strong_no_complete_native_table _).symm

theorem oeis_strong_no_below_offset_empty (nmax : Int) (small : nmax < 1) (caches : StandaloneValidHeaderNoStrongCaches) :
    oeisStrongNoHeaderIntegerSequence nmax caches = ([], caches) := by
  rw [oeisStrongNoHeaderIntegerSequence, ite_eq_left small]

theorem oeis_strong_no_raw_empty_boundary :
    OeisStrongNoHeaderNative 0 = 0 ∧ OeisStrongNoHeaderNumber 0 = 1 :=
  ⟨rfl, oeis_strong_no_empty_graph_count⟩

end ReducibleFlow.Formal

