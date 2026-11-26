module
public import GraphMassWeights
public import WeightedSelectionSieve
public import WeightedGrouping

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def selectedSourceWeight (labels : List V) (capacity : V → Nat)
    (chosen : V → Prop) : Nat := by
  classical
  exact (labels.map (fun v => if chosen v then capacity v else 1)).prod

theorem selected_source_weight_insert {v : V} {labels : List V} (fresh : v ∉ labels)
    (capacity : V → Nat) (chosen : V → Prop) :
    selectedSourceWeight (v :: labels) capacity (fun x => x = v ∨ chosen x) =
      capacity v * selectedSourceWeight labels capacity chosen := by
  classical
  unfold selectedSourceWeight
  simp only [List.map_cons, List.prod_cons, eq_self, true_or, if_true]
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro x member
  have different : x ≠ v := fun same => fresh (same ▸ member)
  simp [different]

theorem selected_source_weight_erase {v : V} {labels : List V} (fresh : v ∉ labels)
    (capacity : V → Nat) (chosen : V → Prop) :
    selectedSourceWeight (v :: labels) capacity (fun x => x ≠ v ∧ chosen x) =
      selectedSourceWeight labels capacity chosen := by
  classical
  unfold selectedSourceWeight
  simp only [List.map_cons, List.prod_cons, ne_eq, eq_self, not_true_eq_false,
    false_and, if_false, Nat.one_mul]
  apply congrArg List.prod
  apply List.map_congr_left
  intro x member
  have different : x ≠ v := fun same => fresh (same ▸ member)
  simp [different]

theorem sum_map_mul_left_nat (labels : List V) (c : Nat) (weight : V → Nat) :
    (labels.map (fun v => c * weight v)).sum = c * (labels.map weight).sum := by
  induction labels with
  | nil => simp
  | cons v labels ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- The exact weighted capacity of arbitrary subsets of source arcs.
Duplicate-free source labels ensure that each arc subset occurs once. -/
theorem source_subset_capacity {labels : List V} (nodup : labels.Nodup) (capacity : V → Nat) :
    ((predicateCandidates labels).map (selectedSourceWeight labels capacity)).sum =
      (labels.map (fun v => 1 + capacity v)).prod := by
  classical
  induction labels with
  | nil => rfl
  | cons v labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    rw [predicateCandidates, List.map_append, List.sum_append, List.map_map, List.map_map]
    simp only [Function.comp_def]
    have inserted : (fun chosen =>
        selectedSourceWeight (v :: labels) capacity (fun x => x = v ∨ chosen x)) =
        (fun chosen => capacity v * selectedSourceWeight labels capacity chosen) :=
      funext (fun chosen => selected_source_weight_insert fresh capacity chosen)
    have erased : (fun chosen =>
        selectedSourceWeight (v :: labels) capacity (fun x => x ≠ v ∧ chosen x)) =
        selectedSourceWeight labels capacity :=
      funext (fun chosen => selected_source_weight_erase fresh capacity chosen)
    rw [inserted, erased, sum_map_mul_left_nat, ih tail]
    simp only [List.map_cons, List.prod_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem selected_source_weight_zero {labels : List V} {chosen : V → Prop}
    (zero : selectionSize labels chosen = 0) (capacity : V → Nat) :
    selectedSourceWeight labels capacity chosen = 1 := by
  classical
  have weights : (labels.map (fun v => if chosen v then capacity v else 1)) =
      labels.map (fun _ => 1) := by
    apply List.map_congr_left
    intro v member
    exact if_neg (selection_size_zero_no_member zero member)
  unfold selectedSourceWeight
  rw [weights, product_map_ones]

/-- Nonempty source choices give the quotient-arc capacity, excluding
the empty choice of weight one rather than forbidding zero-capacity labels. -/
theorem nonempty_source_subset_capacity {labels : List V} (nodup : labels.Nodup)
    (capacity : V → Nat) :
    ((predicateCandidates labels).map (fun chosen => if selectionSize labels chosen = 0 then 0 else
      selectedSourceWeight labels capacity chosen)).sum =
      (labels.map (fun v => 1 + capacity v)).prod - 1 := by
  classical
  have split : ∀ chosen : V → Prop,
      selectedSourceWeight labels capacity chosen =
        (if selectionSize labels chosen = 0 then 0 else selectedSourceWeight labels capacity chosen) +
        (if selectionSize labels chosen = 0 then 1 else 0) := by
    intro chosen
    by_cases zero : selectionSize labels chosen = 0
    · rw [if_pos zero, if_pos zero, selected_source_weight_zero zero]
    · rw [if_neg zero, if_neg zero, Nat.add_zero]
  have emptyCount : ((predicateCandidates labels).map (fun chosen =>
      if selectionSize labels chosen = 0 then (1 : Nat) else 0)).sum = 1 := by
    have count := sum_map_predicate_integer (predicateCandidates labels)
      (fun chosen => selectionSize labels chosen = 0)
    have casts : (fun chosen : V → Prop =>
        if selectionSize labels chosen = 0 then (1 : Int) else 0) =
        (fun chosen => ((if selectionSize labels chosen = 0 then 1 else 0 : Nat) : Int)) := by
      funext chosen
      by_cases zero : selectionSize labels chosen = 0 <;> simp [zero]
    rw [casts] at count
    rw [sum_map_nat_cast] at count
    rw [predicate_candidates_size_count nodup, binomial_zero_column] at count
    exact Int.ofNat_inj.mp count
  have total := source_subset_capacity nodup capacity
  rw [show ((predicateCandidates labels).map (selectedSourceWeight labels capacity)).sum =
      ((predicateCandidates labels).map (fun chosen =>
        (if selectionSize labels chosen = 0 then 0 else selectedSourceWeight labels capacity chosen) +
        (if selectionSize labels chosen = 0 then 1 else 0))).sum
      from congrArg List.sum (List.map_congr_left (fun chosen _ => split chosen)),
    sum_map_add_weights, emptyCount] at total
  omega

theorem product_power_two (labels : List V) (mass : V → Nat) :
    (labels.map (fun v => 2 ^ mass v)).prod = 2 ^ (labels.map mass).sum := by
  induction labels with
  | nil => rfl
  | cons v labels ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, ih, Nat.pow_add]

theorem mass_source_capacity_product (labels : List V) (mass : V → Nat) :
    (labels.map (fun v => 1 + (2 ^ mass v - 1))).prod = 2 ^ (labels.map mass).sum := by
  have powers : ∀ v : V, 1 + (2 ^ mass v - 1) = 2 ^ mass v := by
    intro v
    have positive : 0 < 2 ^ mass v := Nat.pow_pos (by decide)
    omega
  rw [show (labels.map (fun v => 1 + (2 ^ mass v - 1))) = labels.map (fun v => 2 ^ mass v)
    from List.map_congr_left (fun v _ => powers v)]
  exact product_power_two labels mass

theorem mass_source_subset_capacity {labels : List V} (nodup : labels.Nodup) (mass : V → Nat) :
    ((predicateCandidates labels).map (selectedSourceWeight labels (fun v => 2 ^ mass v - 1))).sum =
      2 ^ (labels.map mass).sum := by
  rw [source_subset_capacity nodup, mass_source_capacity_product]

theorem mass_nonempty_source_subset_capacity {labels : List V} (nodup : labels.Nodup) (mass : V → Nat) :
    ((predicateCandidates labels).map (fun chosen => if selectionSize labels chosen = 0 then 0 else
      selectedSourceWeight labels (fun v => 2 ^ mass v - 1) chosen)).sum =
      2 ^ (labels.map mass).sum - 1 := by
  rw [nonempty_source_subset_capacity nodup, mass_source_capacity_product]

theorem retained_mass_without_root {labels : List V} (nodup : labels.Nodup)
    (root : V) (member : root ∈ labels) (mass : V → Nat) :
    ((labels.filter (fun v => @decide (v ≠ root) (Classical.propDecidable _))).map mass).sum +
      mass root = (labels.map mass).sum := by
  classical
  induction labels with
  | nil => cases member
  | cons v labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    by_cases same : v = root
    · subst v
      have retained : labels.filter (fun v => @decide (v ≠ root) (Classical.propDecidable _)) = labels := by
        apply List.filter_eq_self.mpr
        intro v member
        exact @decide_eq_true (v ≠ root) (Classical.propDecidable _)
          (fun same => fresh (same ▸ member))
      rw [List.filter_cons_of_neg (by simp), retained]
      simp only [List.map_cons, List.sum_cons, Nat.add_comm]
    · have inTail : root ∈ labels := (List.mem_cons.mp member).resolve_left (Ne.symm same)
      rw [List.filter_cons_of_pos
        (p := fun v => @decide (v ≠ root) (Classical.propDecidable _))
        (@decide_eq_true (v ≠ root) (Classical.propDecidable _) same)]
      simp only [List.map_cons, List.sum_cons]
      have remaining := ih tail inTail
      omega

/-- Optional arcs back to the block's own root are independent source
choices, with the root itself excluded to keep the graph loopless. -/
theorem own_root_return_capacity {labels : List V} (nodup : labels.Nodup)
    (root : V) (member : root ∈ labels) (mass : V → Nat) :
    let sources := labels.filter (fun v => @decide (v ≠ root) (Classical.propDecidable _))
    ((predicateCandidates sources).map
      (selectedSourceWeight sources (fun v => 2 ^ mass v - 1))).sum =
      2 ^ ((labels.map mass).sum - mass root) := by
  classical
  dsimp only
  rw [mass_source_subset_capacity (nodup.sublist List.filter_sublist)]
  have masses := retained_mass_without_root nodup root member mass
  congr 1
  omega

end ReducibleFlow.Formal

