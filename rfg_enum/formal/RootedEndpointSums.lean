module
public import PermutationEndpointSums

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def wordEndpointSum (alphabet : List V) (fallback : V) (observe : V → Nat) : Nat :=
  if alphabet = [] then observe fallback
  else Factorial (alphabet.length - 1) * (alphabet.map observe).sum

theorem permutation_word_endpoint_sum (alphabet : List V) (nodup : alphabet.Nodup)
    (fallback : V) (observe : V → Nat) :
    ((permutationWordListing alphabet nodup).elements.map
      (fun word => observe (word.val.getLastD fallback))).sum =
      wordEndpointSum alphabet fallback observe := by
  by_cases empty : alphabet = []
  · rw [permutation_word_evaluation alphabet nodup
      (fun word => observe (word.getLastD fallback))]
    simp only [wordEndpointSum, empty, if_true, distinctWordCandidates,
      List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.getLastD_nil, Nat.add_zero]
  · rw [wordEndpointSum, if_neg empty]
    exact permutation_word_last_weighted_sum alphabet nodup empty fallback observe

theorem rooted_cycle_order_endpoint_sum (vertices : FiniteListing V) (root : V)
    (observe : V → Nat) :
    ((rootedCycleOrderListing vertices root).elements.map
      (fun order => observe (orderedFanEnd vertices root order))).sum =
      wordEndpointSum (vertices.elements.erase root) root observe := by
  have transported := weighted_sum_relabel
    (rootedCycleOrderListing vertices root)
    (permutationWordListing (vertices.elements.erase root) (vertices.nodup.erase root))
    (rootedOrderPermutationLabels vertices root)
    (fun order => observe (orderedFanEnd vertices root order))
    (fun word => observe (word.val.getLastD root))
    (fun order => by
      rw [orderedFanEnd, List.getLast_eq_getLastD]
      rfl)
  exact transported.trans (permutation_word_endpoint_sum
    (vertices.elements.erase root) (vertices.nodup.erase root) root observe)

theorem word_endpoint_sum_empty (fallback : V) (observe : V → Nat) :
    wordEndpointSum [] fallback observe = observe fallback := by
  simp only [wordEndpointSum, if_true]

theorem word_endpoint_sum_nonempty (alphabet : List V) (nonempty : alphabet ≠ [])
    (fallback : V) (observe : V → Nat) :
    wordEndpointSum alphabet fallback observe =
      Factorial (alphabet.length - 1) * (alphabet.map observe).sum := by
  simp only [wordEndpointSum, if_neg nonempty]

end ReducibleFlow.Formal

