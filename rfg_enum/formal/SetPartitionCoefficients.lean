module
public import SetPartitionAssembly
public import ExponentialSeriesCoefficients

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem subset_natural_size_sum (vertices : FiniteListing V) (weight : Nat → Nat) :
    ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
      weight (selectionSize vertices.elements selected))).sum =
      ((finListing (vertices.elements.length + 1)).elements.map (fun i =>
        Binomial vertices.elements.length i.val * weight i.val)).sum := by
  classical
  let tag : (V → Prop) → Fin (vertices.elements.length + 1) := fun selected =>
    ⟨selectionSize vertices.elements selected, Nat.lt_succ_of_le (selection_size_bound _ _)⟩
  have grouped := finite_weighted_grouping
    (predicateListing vertices.elements vertices.complete).elements
    (finListing (vertices.elements.length + 1)) tag (fun i => weight i.val)
  have counts : ∀ i : Fin (vertices.elements.length + 1),
      (((predicateListing vertices.elements vertices.complete).elements).filter
        (fun selected => decide (tag selected = i))).length = Binomial vertices.elements.length i.val := by
    intro i
    have masks : (fun selected : V → Prop => decide (tag selected = i)) =
        (fun selected => decide (selectionSize vertices.elements selected = i.val)) := by
      funext selected
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun same => congrArg Fin.val same, fun same => Fin.ext same⟩
    rw [masks]
    have counted := finite_subset_size_count vertices i.val
    rw [cardinality_from_listing _ (subsetSizeListing vertices i.val), subsetSizeListing,
      subtypeListing_length] at counted
    exact counted
  exact grouped.trans (congrArg List.sum (List.map_congr_left (fun i _ => by rw [counts i])))

theorem set_partition_number_recurrence (content : Nat → Nat) (n : Nat) :
    SetPartitionNumber content (n + 1) =
      ((finListing (n + 1)).elements.map (fun i =>
        Binomial n i.val * content (i.val + 1) * SetPartitionNumber content (n - i.val))).sum := by
  have initial := set_partition_count_by_size (sumListing unitListing (finListing n)) content
  have size : (sumListing unitListing (finListing n)).elements.length = n + 1 := by
    simp only [sumListing, unitListing, List.length_append, List.length_map, List.length_cons,
      List.length_nil, fin_listing_length]
    omega
  rw [size] at initial
  refine initial.symm.trans ((set_partition_sum_unit_recurrence (finListing n) content).trans ?_)
  have terms : ∀ selected : Fin n → Prop,
      content (1 + (subtypeListing (finListing n) selected).elements.length) *
        setPartitionSum (subtypeListing (finListing n) (fun v => ¬ selected v)) content =
      content (selectionSize (finListing n).elements selected + 1) *
        SetPartitionNumber content (n - selectionSize (finListing n).elements selected) := by
    intro selected
    have split := subset_and_complement_size (finListing n) selected
    have chosen := selection_size_listing (finListing n) selected
    have absent : (subtypeListing (finListing n) (fun v => ¬ selected v)).elements.length =
        n - selectionSize (finListing n).elements selected := by
      rw [fin_listing_length] at split
      omega
    rw [set_partition_count_by_size, absent, ← chosen, Nat.add_comm 1]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (predicateListing (finListing n).elements (finListing n).complete).elements)
    (fun selected _ => terms selected))
  refine changed.trans ?_
  have grouped := subset_natural_size_sum (finListing n) (fun i =>
    content (i + 1) * SetPartitionNumber content (n - i))
  rw [fin_listing_length] at grouped
  exact grouped.trans (congrArg List.sum (List.map_congr_left (fun i _ => (Nat.mul_assoc _ _ _).symm)))

def partitionExponential (content : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => ((List.finRange (n + 1)).map (fun i =>
      Binomial n i.val * content (i.val + 1) * partitionExponential content (n - i.val))).sum
termination_by n => n
decreasing_by omega

theorem set_partition_exponential_exact (content : Nat → Nat) (n : Nat) :
    partitionExponential content n = SetPartitionNumber content n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [partitionExponential, set_partition_number_zero]
    | succ n =>
      rw [partitionExponential, set_partition_number_recurrence]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (n - i.val) (by omega)]

/-- An all-orders executable exponential-assembly recurrence on the actual
forest counts. The remaining tree equation is a distinct proof obligation. -/
theorem focus_forest_exponential_recurrence (n : Nat) :
    FocusTopNumber n = partitionExponential FocusTreeNumber n :=
  (focus_forest_set_partition_number n).trans (set_partition_exponential_exact FocusTreeNumber n).symm

end ReducibleFlow.Formal

