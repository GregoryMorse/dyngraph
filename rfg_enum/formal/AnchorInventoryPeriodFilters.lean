module
public import EquivariantInventoryHistogramRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

open Classical

theorem invariant_subset_power_value (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (n : Nat) (v : {v // selected.val v}) :
    (((invariantSubsetPermutation permutation selected).power n).forward v).val = (permutation.power n).forward v.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [label_power_succ_apply, label_power_succ_apply]
    exact congrArg permutation.forward ih

theorem invariant_subset_exact_period (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (v : {v // selected.val v}) (period : Nat) (exactReturn : ExactPermutationPeriod permutation v.val period) :
    ExactPermutationPeriod (invariantSubsetPermutation permutation selected) v period := by
  refine ⟨exactReturn.1, Subtype.ext ((invariant_subset_power_value permutation selected period v).trans exactReturn.2.1), ?_⟩
  intro n positive before returned
  exact exactReturn.2.2 n positive before ((invariant_subset_power_value permutation selected n v).symm.trans
    (congrArg Subtype.val returned))

theorem anchor_period_inventory_coefficient_zero (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) (inventory : Nat → Nat) (length returnLength : Nat)
    (returns : (permutation.power returnLength).forward anchor = anchor) (missing : ¬ length + 1 ∣ returnLength) :
    anchorPeriodInventoryCoefficient vertices permutation anchor selected inventory length = 0 := by
  have restrictedReturns : ((invariantSubsetPermutation permutation selected.val).power returnLength).forward
      ⟨anchor, selected.property⟩ = ⟨anchor, selected.property⟩ :=
    Subtype.ext ((invariant_subset_power_value permutation selected.val returnLength ⟨anchor, selected.property⟩).trans returns)
  have zero := exact_single_orbit_number_zero_of_nondvd (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) length ⟨anchor, selected.property⟩ ⟨anchor, selected.property⟩
    returnLength restrictedReturns missing
  unfold anchorPeriodInventoryCoefficient
  rw [zero]
  split <;> simp only [Nat.zero_mul]

theorem selected_anchor_cycle_length_bound (vertices : FiniteListing V) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) :
    sizes (atlas.labels.forward anchor).fst ≤ (subtypeListing vertices selected.val.val).elements.length := by
  let root : {v // selected.val.val v} := ⟨anchor, selected.property⟩
  have exactRoot := invariant_subset_exact_period permutation selected.val root _ (cycle_atlas_exact_period atlas anchor)
  obtain ⟨period, bounded, exactPeriod⟩ := finite_permutation_exact_period (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) root
  have same := exact_permutation_period_unique (invariantSubsetPermutation permutation selected.val) root _ _ exactRoot exactPeriod
  exact same.symm ▸ bounded

set_option maxHeartbeats 800000 in
/-- The anchor cycle, rather than the whole selected vertex set, bounds
the period sum. All nondivisor terms are proved zero before removal. -/
theorem anchor_inventory_coefficient_divisor_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) (inventory : Nat → Nat) :
    anchorInventoryCoefficient vertices permutation anchor selected inventory =
      NatPrefixSum (sizes (atlas.labels.forward anchor).fst) (fun length =>
        if length + 1 ∣ sizes (atlas.labels.forward anchor).fst then
          anchorPeriodInventoryCoefficient vertices permutation anchor selected inventory length else 0) := by
  let anchorLength := sizes (atlas.labels.forward anchor).fst
  let weight := anchorPeriodInventoryCoefficient vertices permutation anchor selected inventory
  have returns := (cycle_atlas_exact_period atlas anchor).2.1
  have zero : ∀ length, ¬ length + 1 ∣ anchorLength → weight length = 0 :=
    fun length missing => anchor_period_inventory_coefficient_zero vertices permutation anchor selected inventory length anchorLength returns missing
  have truncated := nat_prefix_sum_truncate weight anchorLength (subtypeListing vertices selected.val.val).elements.length
    (selected_anchor_cycle_length_bound vertices permutation sizes positive atlas anchor selected) (by
      intro length lower _
      apply zero length
      intro divides
      have below := Nat.le_of_dvd (positive (atlas.labels.forward anchor).fst) divides
      omega)
  refine truncated.trans ?_
  apply congrArg (NatPrefixSum anchorLength)
  funext length
  by_cases divides : length + 1 ∣ anchorLength
  · rw [if_pos divides]
  · rw [if_neg divides, zero length divides]

theorem occupied_cycle_inventory_coefficient_zero (vertices : FiniteListing V) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) (inventory : Nat → Nat) (length : Nat) (i : I)
    (occupied : (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward selected.val i)
    (missing : ¬ length + 1 ∣ sizes i) : anchorPeriodInventoryCoefficient vertices permutation anchor selected inventory length = 0 := by
  let vertex := atlas.labels.backward (cyclicAtlasOrigin sizes positive i)
  have member : selected.val.val vertex := occupied
  have returns := (cycle_atlas_exact_period atlas vertex).2.1
  change (permutation.power (sizes (atlas.labels.forward (atlas.labels.backward (cyclicAtlasOrigin sizes positive i))).fst)).forward vertex = vertex at returns
  rw [atlas.labels.right_inverse] at returns
  have restrictedReturns : ((invariantSubsetPermutation permutation selected.val).power (sizes i)).forward
      ⟨vertex, member⟩ = ⟨vertex, member⟩ :=
    Subtype.ext ((invariant_subset_power_value permutation selected.val (sizes i) ⟨vertex, member⟩).trans returns)
  have zero := exact_single_orbit_number_zero_of_nondvd (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) length ⟨anchor, selected.property⟩ ⟨vertex, member⟩
    (sizes i) restrictedReturns missing
  unfold anchorPeriodInventoryCoefficient
  rw [zero]
  split <;> simp only [Nat.zero_mul]

end ReducibleFlow.Formal

