module
public import StandaloneEverywhereDAGCountModels

@[expose] public section

/-! Actual count_labeled_flat_strong: the singleton branch, the sparse
joint DAG table, literal shifts and left-associated integer products. -/
namespace ReducibleFlow.Formal

def standaloneEverywhereFlatStrongQuery (n : Nat) (state : StandaloneEverywhereDAGState) :
    Int × StandaloneEverywhereDAGState :=
  if n = 1 then (1, state) else
    let d := n - 1
    let dag := standaloneEverywhereDAGSourceQuery d state
    ((dag.1.map (fun entry => entry.2 * ((1 : Nat) <<< (d - entry.1.1) : Int) *
      ((1 : Nat) <<< (d - entry.1.2) : Int))).sum, dag.2)

theorem standalone_everywhere_flat_strong_singleton (state : StandaloneEverywhereDAGState) :
    standaloneEverywhereFlatStrongQuery 1 state = (1, state) := rfl

theorem standalone_everywhere_flat_strong_query_models (n : Nat) (positive : 0 < n)
    (state : StandaloneEverywhereDAGState) (model : StandaloneEverywhereDAGCacheModels state) :
    (standaloneEverywhereFlatStrongQuery n state).1 = (FlatStrongNumber n : Int) ∧
      StandaloneEverywhereDAGCacheModels (standaloneEverywhereFlatStrongQuery n state).2 := by
  by_cases singleton : n = 1
  · subst n
    rw [standalone_everywhere_flat_strong_singleton, flat_strong_number_one]
    exact ⟨rfl, model⟩
  · have dag := standalone_everywhere_dag_source_query_count_models (n - 1) state model
    simp only [standaloneEverywhereFlatStrongQuery, singleton, ite_false]
    constructor
    · have observation := dag.1 (fun key => (2 ^ (n - 1 - key.1) : Nat) * (2 ^ (n - 1 - key.2) : Nat))
      have ordered : ((standaloneEverywhereDAGSourceQuery (n - 1) state).1.map (fun entry =>
          entry.2 * ((1 : Nat) <<< (n - 1 - entry.1.1) : Int) *
            ((1 : Nat) <<< (n - 1 - entry.1.2) : Int))).sum =
          weightedTableObservation (standaloneEverywhereDAGSourceQuery (n - 1) state).1
            (fun key => (2 ^ (n - 1 - key.1) : Nat) * (2 ^ (n - 1 - key.2) : Nat)) := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro entry _
        simp only [Nat.one_shiftLeft, Int.mul_assoc]
      rw [ordered, observation]
      have predecessor : n - 1 + 1 = n := by omega
      have formula := flat_strong_number_formula (n - 1)
      rw [predecessor] at formula
      rw [formula]
      unfold standaloneEverywhereDAGCountObservation
      rw [predecessor]
      unfold IntPrefixSum NatPrefixSum
      simp only [dag_source_sink_table_exact, Int.natCast_mul,
        ← sum_map_nat_cast, Int.mul_assoc]
    · exact dag.2

theorem standalone_everywhere_flat_strong_source_count (n : Nat) (positive : 0 < n) :
    (standaloneEverywhereFlatStrongQuery n []).1.toNat = FlatStrongNumber n := by
  rw [(standalone_everywhere_flat_strong_query_models n positive []
    standalone_everywhere_dag_empty_cache_models).1, Int.toNat_natCast]

end ReducibleFlow.Formal

