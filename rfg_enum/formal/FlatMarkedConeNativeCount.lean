module
public import FlatMarkedFixedCoreShellBijection
public import SingleSourceArithmetic

@[expose] public section

/-! Whole cone sink-cover cardinality against the genuine SSD executable table. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

theorem flat_marked_single_source_weighted_sum (vertices : FiniteListing V) (value : Nat → Nat → Int) :
    ((fixedSingleSourceDAGListing vertices).elements.map (fun graph =>
      value (selectionSize (sumListing unitListing vertices).elements (fun v => graph.val.val (.inl ()) v))
        (selectionSize (sumListing unitListing vertices).elements (Sink graph.val.val)))).sum =
    IntPrefixSum ((sumListing unitListing vertices).elements.length + 1) (fun d =>
      IntPrefixSum ((sumListing unitListing vertices).elements.length + 1) (fun t =>
        (SingleSourceSinkCount vertices d t : Int) * value d t)) := by
  have grouped := integer_pair_weighted_tag_grouping (fixedSingleSourceDAGListing vertices).elements
    ((sumListing unitListing vertices).elements.length + 1)
    ((sumListing unitListing vertices).elements.length + 1)
    (fun graph => selectionSize (sumListing unitListing vertices).elements (fun v => graph.val.val (.inl ()) v))
    (fun graph => selectionSize (sumListing unitListing vertices).elements (Sink graph.val.val))
    (fun graph _ => ⟨Nat.lt_succ_of_le (selection_size_bound _ _), Nat.lt_succ_of_le (selection_size_bound _ _)⟩)
    (fun _ => (1 : Int)) value
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply int_prefix_sum_congr
  intro d _
  apply int_prefix_sum_congr
  intro t _
  rw [finite_listing_indicator_count_integer]
  rfl

theorem flat_marked_cone_single_source_count (vertices : FiniteListing V) :
    (finiteCardinality ⟨flatMarkedConeListing (sumListing unitListing vertices) (.inl ())⟩ : Int) =
    IntPrefixSum ((sumListing unitListing vertices).elements.length + 1) (fun d =>
      IntPrefixSum ((sumListing unitListing vertices).elements.length + 1) (fun t =>
        (SingleSourceSinkCount vertices d t : Int) *
          (2 ^ ((sumListing unitListing vertices).elements.length - t) : Nat))) := by
  rw [flat_marked_cone_whole_weighted_count, ← sum_map_nat_cast]
  have relabel := weighted_sum_relabel_integer
    (subtypeListing (dagraphListing (sumListing unitListing vertices))
      (fun dag => ∀ c, Source dag.val c ↔ c = Sum.inl ()))
    (fixedSingleSourceDAGListing vertices)
    ({ forward := id, backward := id, left_inverse := fun _ => rfl,
       right_inverse := fun _ => rfl } : LabelIso (FixedSingleSourceDAG V) (FixedSingleSourceDAG V))
    (fun graph => (2 ^ ((sumListing unitListing vertices).elements.length -
      selectionSize (sumListing unitListing vertices).elements (Sink graph.val.val)) : Nat))
    (fun graph => (2 ^ ((sumListing unitListing vertices).elements.length -
      selectionSize (sumListing unitListing vertices).elements (Sink graph.val.val)) : Nat))
    (fun _ => rfl)
  rw [relabel]
  exact flat_marked_single_source_weighted_sum vertices (fun _ t =>
    (2 ^ ((sumListing unitListing vertices).elements.length - t) : Nat))

def flatMarkedConeNative (n : Nat) : Int :=
  IntPrefixSum (n + 1) (fun d => IntPrefixSum (n + 1) (fun t =>
    singleSourceSinkTable n d t * (2 ^ (n - t) : Nat)))

theorem flat_marked_cone_native_count (n : Nat) :
    (finiteCardinality ⟨flatMarkedConeListing (sumListing unitListing (finListing n)) (.inl ())⟩ : Int) =
      flatMarkedConeNative (n + 1) := by
  have size : (sumListing unitListing (finListing n)).elements.length = n + 1 := by
    simp [sumListing, unitListing, fin_listing_length]
  rw [flat_marked_cone_single_source_count (finListing n), size]
  unfold flatMarkedConeNative
  apply int_prefix_sum_congr
  intro d _
  apply int_prefix_sum_congr
  intro t _
  rw [single_source_sink_table_exact]
  rfl

theorem flat_marked_cone_native_nonnegative (n : Nat) : 0 ≤ flatMarkedConeNative (n + 1) := by
  rw [← flat_marked_cone_native_count n]
  exact Int.natCast_nonneg _

theorem flat_marked_cone_native_nat_count (n : Nat) :
    finiteCardinality ⟨flatMarkedConeListing (sumListing unitListing (finListing n)) (.inl ())⟩ =
      (flatMarkedConeNative (n + 1)).toNat := by
  have counted := congrArg Int.toNat (flat_marked_cone_native_count n)
  simpa only [Int.toNat_natCast] using counted

theorem flat_marked_cone_native_singleton : flatMarkedConeNative 1 = 1 := by
  simp [flatMarkedConeNative, IntPrefixSum, singleSourceSinkTable, finListing, List.finRange_succ]

end ReducibleFlow.Formal

