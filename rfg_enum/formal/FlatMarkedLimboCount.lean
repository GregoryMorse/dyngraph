module
public import SelfcoreNonterminalNativeLevels
public import BipartiteColumns
public import RefinedDAGArithmetic

@[expose] public section

/-! Literal flat-marked limbo factor: every level DAG, every sink-covering
portal-shot subset and every pool-to-level matrix covering all DAG sources. -/
namespace ReducibleFlow.Formal
universe u w
variable {V : Type u} {P : Type w}

abbrev FlatMarkedLimboData (V : Type u) (P : Type w) :=
  Sigma (fun dag : DAGraph V => CoverPredicate (Sink dag.val) × RequiredColumns P V (Source dag.val))

noncomputable def flatMarkedLimboListing (vertices : FiniteListing V) (pool : FiniteListing P) :
    FiniteListing (FlatMarkedLimboData V P) :=
  sigmaListing (dagraphListing vertices) (fun dag => productListing
    (coverPredicateListing vertices (Sink dag.val))
    (requiredColumnsListing pool vertices (Source dag.val)))

theorem flat_marked_limbo_pool_count (vertices : FiniteListing V) (pool : FiniteListing P)
    (required : V → Prop) :
    finiteCardinality ⟨requiredColumnsListing pool vertices required⟩ =
      (2 ^ pool.elements.length - 1) ^ selectionSize vertices.elements required *
        2 ^ (pool.elements.length * (vertices.elements.length - selectionSize vertices.elements required)) := by
  classical
  rw [required_columns_count]
  have grouped : ∀ labels : List V,
      (labels.map (fun v => if required v then 2 ^ pool.elements.length - 1 else 2 ^ pool.elements.length)).prod =
      (2 ^ pool.elements.length - 1) ^ selectionSize labels required *
        (2 ^ pool.elements.length) ^ selectionSize labels (fun v => ¬ required v) := by
    intro labels
    induction labels with
    | nil => rfl
    | cons v labels ih =>
      by_cases hit : required v <;>
        simp [selectionSize, hit, ih, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [grouped]
  have size : selectionSize vertices.elements (fun v => ¬ required v) =
      vertices.elements.length - selectionSize vertices.elements required := by
    have split := selection_size_complement vertices.elements required
    omega
  rw [size, ← Nat.pow_mul]

theorem flat_marked_limbo_whole_weighted_count (vertices : FiniteListing V) (pool : FiniteListing P) :
    finiteCardinality ⟨flatMarkedLimboListing vertices pool⟩ =
      ((dagraphListing vertices).elements.map (fun dag =>
        2 ^ (vertices.elements.length - selectionSize vertices.elements (Sink dag.val)) *
        (2 ^ pool.elements.length - 1) ^ selectionSize vertices.elements (Source dag.val) *
        2 ^ (pool.elements.length * (vertices.elements.length - selectionSize vertices.elements (Source dag.val))))).sum := by
  rw [cardinality_sigma (dagraphListing vertices) (fun dag =>
    ⟨productListing (coverPredicateListing vertices (Sink dag.val))
      (requiredColumnsListing pool vertices (Source dag.val))⟩)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro dag _
  rw [cardinality_product ⟨coverPredicateListing vertices (Sink dag.val)⟩
    ⟨requiredColumnsListing pool vertices (Source dag.val)⟩,
    cover_predicate_count, flat_marked_limbo_pool_count, ← Nat.mul_assoc]

theorem flat_marked_limbo_source_sink_count (vertices : FiniteListing V) (pool : FiniteListing P) :
    finiteCardinality ⟨flatMarkedLimboListing vertices pool⟩ =
      NatPrefixSum (vertices.elements.length + 1) (fun s => NatPrefixSum (vertices.elements.length + 1)
        (fun t => DAGSourceSinkCount vertices s t * 2 ^ (vertices.elements.length - t) *
          (2 ^ pool.elements.length - 1) ^ s * 2 ^ (pool.elements.length * (vertices.elements.length - s)))) := by
  classical
  rw [flat_marked_limbo_whole_weighted_count]
  let tag := dagSourceSinkTag vertices
  let weight : Fin (vertices.elements.length + 1) × Fin (vertices.elements.length + 1) → Nat :=
    fun pair => 2 ^ (vertices.elements.length - pair.2.val) *
      (2 ^ pool.elements.length - 1) ^ pair.1.val *
      2 ^ (pool.elements.length * (vertices.elements.length - pair.1.val))
  change ((dagraphListing vertices).elements.map (fun dag => weight (tag dag))).sum = _
  rw [finite_weighted_grouping (dagraphListing vertices).elements
    (productListing (finListing (vertices.elements.length + 1)) (finListing (vertices.elements.length + 1)))
    tag weight, weighted_product_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [dag_source_sink_tag_count vertices (s, t)]
  simp only [weight, Nat.mul_assoc]

/-- Executable all-order limbo sum using the proved source/sink DAG DP. -/
def flatMarkedLimboNative (gamma pool : Nat) : Nat :=
  NatPrefixSum (gamma + 1) (fun s => NatPrefixSum (gamma + 1) (fun t =>
    (dagSourceSinkTable gamma s t).toNat * 2 ^ (gamma - t) *
      (2 ^ pool - 1) ^ s * 2 ^ (pool * (gamma - s))))

theorem flat_marked_limbo_native_count (gamma pool : Nat) :
    finiteCardinality ⟨flatMarkedLimboListing (finListing gamma) (finListing pool)⟩ =
      flatMarkedLimboNative gamma pool := by
  rw [flat_marked_limbo_source_sink_count (finListing gamma) (finListing pool)]
  simp only [fin_listing_length]
  unfold flatMarkedLimboNative NatPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  dsimp only
  rw [dag_source_sink_table_exact gamma s.val t.val, Int.toNat_natCast]
  rfl

theorem flat_marked_limbo_native_empty (pool : Nat) : flatMarkedLimboNative 0 pool = 1 := by
  simp [flatMarkedLimboNative, NatPrefixSum, dagSourceSinkTable, finListing, List.finRange_succ]

end ReducibleFlow.Formal

