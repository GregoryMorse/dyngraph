module
public import GgfCycleProfileColumns
public import GgfSourceDictionary
public import WeightedIntegerPiSums

@[expose] public section

/-! Actual _mul_ggf iteration: outer i=0..n, then rhs[j] items,
then lhs[i] items, additive dictionary write to sorted(pi+pj).
The full signed coefficient and bounded output getters are proved. -/
namespace ReducibleFlow.Formal

def ggfSourceProductEntry (n i : Nat) (right left : List Nat × Int) : List Nat × Int :=
  (sortedMassList (left.fst ++ right.fst), right.snd * (Binomial n i : Int) * left.snd *
    ((1 : Nat) <<< unrestrictedCycleCross left.fst right.fst : Int))

def ggfSourceMultiplySteps (left right : List GgfWordTable) (n : Nat) : GgfWordTable :=
  (List.finRange (n + 1)).flatMap (fun i =>
    (right.getD (n - i.val) []).flatMap (fun rightEntry =>
      (left.getD i.val []).map (ggfSourceProductEntry n i.val rightEntry)))

def ggfSourceMultiplyLevel (left right : List GgfWordTable) (n : Nat) : GgfWordTable :=
  ggfDictionaryAccumulate (ggfSourceMultiplySteps left right n) []

def ggfSignedConvolution (left right : List GgfWordTable) (n : Nat) (key : List Nat) : Int :=
  IntPrefixSum (n + 1) (fun i =>
    ((right.getD (n - i) []).map (fun rightEntry =>
      ((left.getD i []).map (fun leftEntry =>
        if sortedMassList (leftEntry.fst ++ rightEntry.fst) = key then
          rightEntry.snd * (Binomial n i : Int) * leftEntry.snd *
            (2 ^ unrestrictedCycleCross leftEntry.fst rightEntry.fst : Nat)
        else 0)).sum)).sum)

theorem ggf_source_multiply_complete_coefficient (left right : List GgfWordTable) (n : Nat) (key : List Nat) :
    ggfDictionaryLookup (ggfSourceMultiplyLevel left right n) key = ggfSignedConvolution left right n key := by
  rw [ggfSourceMultiplyLevel, ggf_dictionary_complete_lookup]
  unfold weightedTableLookup weightedTableObservation ggfSourceMultiplySteps ggfSignedConvolution IntPrefixSum
  rw [flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rightEntry _
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro leftEntry _
  by_cases same : sortedMassList (leftEntry.fst ++ rightEntry.fst) = key
  · simp only [Function.comp_def, ggfSourceProductEntry, same, ite_eq_left, Int.mul_one,
      Nat.shiftLeft_eq, Nat.one_mul]
  · simp only [Function.comp_def, ggfSourceProductEntry, same, ite_false, Int.mul_zero]

theorem ggf_source_multiply_level_unique (left right : List GgfWordTable) (n : Nat) :
    ((ggfSourceMultiplyLevel left right n).map Prod.fst).Nodup :=
  ggf_dictionary_accumulate_unique _ [] List.nodup_nil

def ggfSourceMultiply (left right : List GgfWordTable) : List GgfWordTable :=
  List.ofFn (fun n : Fin (min left.length right.length) => ggfSourceMultiplyLevel left right n.val)

theorem ggf_source_multiply_length (left right : List GgfWordTable) :
    (ggfSourceMultiply left right).length = min left.length right.length := List.length_ofFn

theorem ggf_source_multiply_level_getter (left right : List GgfWordTable) (n : Nat)
    (bounded : n < min left.length right.length) :
    (ggfSourceMultiply left right).getD n [] = ggfSourceMultiplyLevel left right n := by
  rw [← List.getElem_eq_getD (h := by rw [ggf_source_multiply_length]; exact bounded)]
  exact List.getElem_ofFn _

theorem ggf_source_multiply_native_getter (left right : List GgfWordTable) (n : Nat)
    (bounded : n < min left.length right.length) (key : List Nat) :
    ggfDictionaryLookup ((ggfSourceMultiply left right).getD n []) key = ggfSignedConvolution left right n key := by
  rw [ggf_source_multiply_level_getter left right n bounded, ggf_source_multiply_complete_coefficient]

theorem ggf_source_multiply_output_unique (left right : List GgfWordTable) (n : Nat)
    (bounded : n < min left.length right.length) :
    (((ggfSourceMultiply left right).getD n []).map Prod.fst).Nodup := by
  rw [ggf_source_multiply_level_getter left right n bounded]
  exact ggf_source_multiply_level_unique left right n

end ReducibleFlow.Formal

