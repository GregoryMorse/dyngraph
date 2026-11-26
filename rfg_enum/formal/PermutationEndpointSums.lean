module
public import TerminalFlatOrders
public import ExpandedMassHistograms

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem permutation_word_evaluation (alphabet : List V) (nodup : alphabet.Nodup)
    (value : List V → Nat) :
    ((permutationWordListing alphabet nodup).elements.map (fun word => value word.val)).sum =
      ((distinctWordCandidates alphabet alphabet.length).map value).sum := by
  change (((distinctWordCandidates alphabet alphabet.length).attach.map _).map _).sum = _
  rw [List.map_map]
  change ((distinctWordCandidates alphabet alphabet.length).attach.map
    (fun word => value word.val)).sum = _
  rw [List.attach_map_val]

theorem distinct_word_first_weighted_sum (n : Nat) (alphabet : List V)
    (size : alphabet.length = n + 1) (fallback : V) (value : V → Nat) :
    ((distinctWordCandidates alphabet (n + 1)).map
      (fun word => value (word.headD fallback))).sum =
      Factorial n * (alphabet.map value).sum := by
  rw [distinctWordCandidates, flat_map_weight_sum_nat]
  have rows :
      (alphabet.map (fun v =>
        (((distinctWordCandidates (alphabet.erase v) n).map (fun word => v :: word)).map
          (fun word => value (word.headD fallback))).sum)) =
      alphabet.map (fun v => Factorial n * value v) := by
    apply List.map_congr_left
    intro v member
    rw [List.map_map]
    change ((distinctWordCandidates (alphabet.erase v) n).map
      (fun _ => value v)).sum = _
    rw [sum_map_constant, distinct_word_candidates_factorial]
    rw [List.length_erase_of_mem member, size]
    omega
  rw [rows, sum_map_mul_left_nat]

theorem permutation_word_first_weighted_sum (alphabet : List V) (nodup : alphabet.Nodup)
    (nonempty : alphabet ≠ []) (fallback : V) (value : V → Nat) :
    ((permutationWordListing alphabet nodup).elements.map
      (fun word => value (word.val.headD fallback))).sum =
      Factorial (alphabet.length - 1) * (alphabet.map value).sum := by
  rw [permutation_word_evaluation alphabet nodup (fun word => value (word.headD fallback))]
  have size : alphabet.length = (alphabet.length - 1) + 1 := by
    have positive : alphabet.length ≠ 0 := fun h => nonempty (List.length_eq_zero_iff.mp h)
    omega
  have summed := distinct_word_first_weighted_sum (alphabet.length - 1) alphabet size fallback value
  rw [← size] at summed
  exact summed

noncomputable def reversePermutationWordLabels (alphabet : List V) :
    LabelIso (PermutationWord alphabet) (PermutationWord alphabet) where
  forward word := ⟨word.val.reverse, (List.reverse_perm word.val).trans word.property⟩
  backward word := ⟨word.val.reverse, (List.reverse_perm word.val).trans word.property⟩
  left_inverse word := Subtype.ext (List.reverse_reverse word.val)
  right_inverse word := Subtype.ext (List.reverse_reverse word.val)

theorem permutation_word_last_weighted_sum (alphabet : List V) (nodup : alphabet.Nodup)
    (nonempty : alphabet ≠ []) (fallback : V) (value : V → Nat) :
    ((permutationWordListing alphabet nodup).elements.map
      (fun word => value (word.val.getLastD fallback))).sum =
      Factorial (alphabet.length - 1) * (alphabet.map value).sum := by
  have reverseSum := weighted_sum_relabel
    (permutationWordListing alphabet nodup) (permutationWordListing alphabet nodup)
    (reversePermutationWordLabels alphabet)
    (fun word => value (word.val.getLastD fallback))
    (fun word => value (word.val.headD fallback))
    (fun word => by
      change value (word.val.getLastD fallback) = value (word.val.reverse.headD fallback)
      simp only [List.getLastD_eq_getLast?, List.headD_eq_head?_getD, List.head?_reverse])
  exact reverseSum.trans (permutation_word_first_weighted_sum alphabet nodup nonempty fallback value)

end ReducibleFlow.Formal

