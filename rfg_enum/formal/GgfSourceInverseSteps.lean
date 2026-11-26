module
public import GgfSourceConvolution

@[expose] public section

/-! Literal _inv_ggf row schedule: i=1..n, j=n-i<n, earlier
res[j] before blocks[i], sorted full key and NEGATIVE additive writes.
Zero cells are retained, with complete signed row coefficients. -/
namespace ReducibleFlow.Formal

def ggfSourceInverseEntry (n i : Nat) (right left : List Nat × Int) : List Nat × Int :=
  let entry := ggfSourceProductEntry n i right left
  (entry.fst, -entry.snd)

def ggfSourceInverseSteps (blocks previous : List GgfWordTable) (n : Nat) : GgfWordTable :=
  (List.finRange n).flatMap (fun index =>
    let i := index.val + 1
    (previous.getD (n - i) []).flatMap (fun rightEntry =>
      (blocks.getD i []).map (ggfSourceInverseEntry n i rightEntry)))

def ggfSourceInverseLevel (blocks previous : List GgfWordTable) (n : Nat) : GgfWordTable :=
  ggfDictionaryAccumulate (ggfSourceInverseSteps blocks previous n) []

def ggfSourceInverseCoefficient (blocks previous : List GgfWordTable) (n : Nat) (key : List Nat) : Int :=
  -IntPrefixSum n (fun index =>
    ((previous.getD (n - (index + 1)) []).map (fun rightEntry =>
      ((blocks.getD (index + 1) []).map (fun leftEntry =>
        if sortedMassList (leftEntry.fst ++ rightEntry.fst) = key then
          rightEntry.snd * (Binomial n (index + 1) : Int) * leftEntry.snd *
            (2 ^ unrestrictedCycleCross leftEntry.fst rightEntry.fst : Nat)
        else 0)).sum)).sum)

theorem ggf_source_inverse_complete_coefficient (blocks previous : List GgfWordTable) (n : Nat) (key : List Nat) :
    ggfDictionaryLookup (ggfSourceInverseLevel blocks previous n) key =
      ggfSourceInverseCoefficient blocks previous n key := by
  rw [ggfSourceInverseLevel, ggf_dictionary_complete_lookup]
  unfold weightedTableLookup weightedTableObservation ggfSourceInverseSteps ggfSourceInverseCoefficient IntPrefixSum
  rw [flat_map_weight_sum_integer, ← sum_map_neg_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro index _
  rw [flat_map_weight_sum_integer, ← sum_map_neg_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rightEntry _
  rw [List.map_map, ← sum_map_neg_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro leftEntry _
  by_cases same : sortedMassList (leftEntry.fst ++ rightEntry.fst) = key
  · simp only [Function.comp_def, ggfSourceInverseEntry, ggfSourceProductEntry, same, ite_eq_left,
      Int.mul_one, Nat.shiftLeft_eq, Nat.one_mul]
  · simp only [Function.comp_def, ggfSourceInverseEntry, ggfSourceProductEntry, same, ite_false,
      Int.mul_zero, Int.neg_zero]

theorem ggf_source_inverse_level_unique (blocks previous : List GgfWordTable) (n : Nat) :
    ((ggfSourceInverseLevel blocks previous n).map Prod.fst).Nodup :=
  ggf_dictionary_accumulate_unique _ [] List.nodup_nil

theorem ggf_source_inverse_reads_earlier (n : Nat) (index : Fin n) :
    n - (index.val + 1) < n := by
  have bounded := index.isLt
  omega

theorem ggf_source_inverse_level_earlier_dependencies (blocks first second : List GgfWordTable) (n : Nat)
    (earlier : ∀ j, j < n → first.getD j [] = second.getD j []) :
    ggfSourceInverseLevel blocks first n = ggfSourceInverseLevel blocks second n := by
  unfold ggfSourceInverseLevel
  apply congrArg (fun steps => ggfDictionaryAccumulate steps [])
  unfold ggfSourceInverseSteps
  apply congrArg (List.flatMap · (List.finRange n))
  funext index
  dsimp only
  rw [earlier _ (ggf_source_inverse_reads_earlier n index)]

end ReducibleFlow.Formal

