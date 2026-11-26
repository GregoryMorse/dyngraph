module
public import HeaderMassMemoization

@[expose] public section

namespace ReducibleFlow.Formal

variable {V : Type}

theorem constant_list_map_nat {V : Type} (labels : List V) (w : Nat) :
    labels.map (fun _ => w) = List.replicate labels.length w := by
  induction labels with
  | nil => rfl
  | cons v tail ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]

theorem unit_retained_mass (vertices : FiniteListing V) (selected : V → Prop) :
    retainedBlockTotalMass vertices (fun _ => 1) selected = selectionSize vertices.elements selected := by
  unfold retainedBlockTotalMass
  change ((subtypeListing vertices selected).elements.map (fun _ => 1)).sum = _
  rw [sum_map_constant, Nat.mul_one, selection_size_listing]

theorem compact_unit_block_factor (n t : Nat) (size : 2 ≤ n) :
    compactMassBlockFactor n (List.replicate t 1) =
      AlternatingSign (n - t) * ((t ^ (n - 1) * 2 ^ (t - 1) : Nat) : Int) := by
  have different : n ≠ 1 := by omega
  have exponent : (n - 2).succ = n - 1 := by omega
  unfold compactMassBlockFactor
  simp only [List.length_replicate, if_neg different, List.map_replicate, List.sum_replicate_nat,
    Nat.mul_one, Nat.pow_one, Nat.one_mul, show (2 : Nat) - 1 = 1 from rfl]
  apply congrArg (fun factor : Nat => AlternatingSign (n - t) * (factor : Int))
  rw [← Nat.mul_assoc, ← Nat.pow_succ, exponent]

theorem all_unit_block_kernel (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length) (t : Nat) :
    blockMassKernel vertices (fun _ => 1) t =
      (Binomial vertices.elements.length t : Int) * AlternatingSign (vertices.elements.length - t) *
        ((t ^ (vertices.elements.length - 1) * 2 ^ (t - 1) : Nat) : Int) := by
  classical
  let factor := compactMassBlockFactor vertices.elements.length (List.replicate t 1)
  have counts := finite_subset_size_count vertices t
  rw [cardinality_from_listing _ (subsetSizeListing vertices t)] at counts
  change (subtypeListing (predicateListing vertices.elements vertices.complete)
    (fun selected => selectionSize vertices.elements selected = t)).elements.length = _ at counts
  rw [subtypeListing_length] at counts
  have term : ∀ selected : V → Prop,
      (if retainedBlockTotalMass vertices (fun _ => 1) selected = t then
        blockSignedMassFactor vertices (fun _ => 1) selected else 0) =
      if selectionSize vertices.elements selected = t then factor else 0 := by
    intro selected
    rw [unit_retained_mass]
    by_cases same : selectionSize vertices.elements selected = t
    · rw [if_pos same, if_pos same, signed_block_factor_retained_mass_list vertices (fun _ => 1) selected]
      change compactMassBlockFactor vertices.elements.length
        ((subtypeListing vertices selected).elements.map (fun _ => 1)) = factor
      rw [constant_list_map_nat, selection_size_listing, same]
    · rw [if_neg same, if_neg same]
  unfold blockMassKernel
  have terms := congrArg List.sum (List.map_congr_left
    (l := (predicateListing vertices.elements vertices.complete).elements) (fun selected _ => term selected))
  refine terms.trans ?_
  rw [sum_map_indicator_filter_integer, counts]
  unfold factor
  rw [compact_unit_block_factor _ _ size, ← Int.mul_assoc]

end ReducibleFlow.Formal

