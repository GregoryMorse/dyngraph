module
public import UnrestrictedGraphFixedCounts
public import UnrestrictedGraphSourceExponent
public import OeisRootedOrbitArithmetic
public import GraphMassWeights

@[expose] public section

/-! Executable unrestricted graph cycle-index cells. The profile word is
the increasing sequence of lengths with their full multiplicities; the
coefficient counts the entire permutation class times its fixed graphs. -/
namespace ReducibleFlow.Formal

variable {V : Type}

def unrestrictedCycleProfileWord (profile : NumericCycleProfile) : List Nat :=
  ((sigmaListing (finListing (profile.bound + 1))
    (fun length => finListing (profile.multiplicity length.val))).elements.map
      (numericCycleProfileIndexLength profile))

def unrestrictedGraphCICell (loops : Bool) (profile : NumericCycleProfile) : Nat :=
  arithmeticCycleClassWeight profile *
    2 ^ unrestrictedGraphSourceExponent loops (unrestrictedCycleProfileWord profile)

theorem unrestricted_profile_word_listing (profile : NumericCycleProfile) :
    unrestrictedCycleProfileWord profile =
      (numericCycleProfileIndexListing profile).elements.map (numericCycleProfileIndexLength profile) := rfl

theorem unrestricted_profile_word_positive (profile : NumericCycleProfile) :
    ∀ a, a ∈ unrestrictedCycleProfileWord profile → 0 < a := by
  intro a member
  obtain ⟨index, _, same⟩ := List.mem_map.mp member
  exact same ▸ numeric_cycle_profile_index_positive profile index

theorem unrestricted_profile_word_weight (profile : NumericCycleProfile) :
    (unrestrictedCycleProfileWord profile).sum = numericCycleProfileWeight profile := by
  rw [← numeric_cycle_profile_vertex_weight]
  exact (cyclic_atlas_vertex_listing_length
    (numericCycleProfileIndexListing profile) (numericCycleProfileIndexLength profile)).symm

theorem unrestricted_profile_word_multiplicity (profile : NumericCycleProfile) (length : Nat) :
    (unrestrictedCycleProfileWord profile).count length = profile.multiplicity length := by
  classical
  rw [unrestricted_profile_word_listing, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  have predicates : (fun index : NumericCycleProfileIndex profile =>
      numericCycleProfileIndexLength profile index == length) =
      (fun index => decide (numericCycleProfileIndexLength profile index = length)) := by
    funext index
    rfl
  change ((numericCycleProfileIndexListing profile).elements.filter
    (fun index => numericCycleProfileIndexLength profile index == length)).length = _
  rw [predicates, ← subtypeListing_length]
  change (tagFiberListing (numericCycleProfileIndexListing profile)
    (numericCycleProfileIndexLength profile) length).elements.length = _
  rw [cycle_index_inventory_length_fiber, numeric_cycle_profile_index_inventory]

theorem unrestricted_cycle_partition_word_injective (n : Nat) (first second : CyclePartition n)
    (same : unrestrictedCycleProfileWord (cyclePartitionNumericProfile n first) =
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile n second)) : first = second := by
  apply Subtype.ext
  funext length
  exact (unrestricted_profile_word_multiplicity _ length).symm.trans
    ((congrArg (fun word => word.count length) same).trans (unrestricted_profile_word_multiplicity _ length))

def unrestrictedGraphSourcePermcount (profile : NumericCycleProfile) : Nat :=
  Factorial (unrestrictedCycleProfileWord profile).sum /
    ((List.finRange (profile.bound + 1)).map (fun length =>
      length.val ^ (unrestrictedCycleProfileWord profile).count length.val *
        Factorial ((unrestrictedCycleProfileWord profile).count length.val))).prod

theorem unrestricted_graph_source_permcount_model (profile : NumericCycleProfile) :
    unrestrictedGraphSourcePermcount profile = arithmeticCycleClassWeight profile := by
  unfold unrestrictedGraphSourcePermcount arithmeticCycleClassWeight numericCycleCentralizerFactor
  simp only [unrestricted_profile_word_weight, unrestricted_profile_word_multiplicity]
  rw [product_map_mul, Nat.mul_comm]

def unrestrictedGraphSourceCounterPermcount (profile : NumericCycleProfile) : Nat :=
  Factorial (unrestrictedCycleProfileWord profile).sum /
    (((List.finRange (profile.bound + 1)).filter (fun length =>
      decide ((unrestrictedCycleProfileWord profile).count length.val ≠ 0))).map (fun length =>
        length.val ^ (unrestrictedCycleProfileWord profile).count length.val *
          Factorial ((unrestrictedCycleProfileWord profile).count length.val))).prod

theorem unrestricted_graph_source_counter_permcount_model (profile : NumericCycleProfile) :
    unrestrictedGraphSourceCounterPermcount profile = arithmeticCycleClassWeight profile := by
  have omittedProduct : ∀ keys : List (Fin (profile.bound + 1)),
      ((keys.filter (fun length => decide ((unrestrictedCycleProfileWord profile).count length.val ≠ 0))).map
        (fun length => length.val ^ (unrestrictedCycleProfileWord profile).count length.val *
          Factorial ((unrestrictedCycleProfileWord profile).count length.val))).prod =
      (keys.map (fun length => length.val ^ (unrestrictedCycleProfileWord profile).count length.val *
        Factorial ((unrestrictedCycleProfileWord profile).count length.val))).prod := by
    intro keys
    induction keys with
    | nil => rfl
    | cons length keys ih =>
      by_cases zero : (unrestrictedCycleProfileWord profile).count length.val = 0
      · simp only [List.filter_cons, zero, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, List.prod_cons, Nat.pow_zero, Factorial, Nat.mul_one, Nat.one_mul, ih]
      · simp only [List.filter_cons, zero, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
          List.map_cons, List.prod_cons, ih]
  unfold unrestrictedGraphSourceCounterPermcount
  rw [omittedProduct]
  exact unrestricted_graph_source_permcount_model profile

theorem unrestricted_graph_ci_source_shift (loops : Bool) (profile : NumericCycleProfile) :
    unrestrictedGraphSourcePermcount profile <<<
      unrestrictedGraphSourceExponent loops (unrestrictedCycleProfileWord profile) =
        unrestrictedGraphCICell loops profile := by
  rw [Nat.shiftLeft_eq, unrestricted_graph_source_permcount_model]
  rfl

theorem unrestricted_graph_ci_fixed_cell (vertices : FiniteListing V) (loops : Bool)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    unrestrictedGraphCICell loops profile = arithmeticCycleClassWeight profile *
      (rootedGraphInvariantListing vertices (fun E => if loops then True else Loopless E) permutation).elements.length := by
  let target := numericCycleProfileVertexListing profile
  let canonical := numericCycleProfilePermutation profile
  have compatible : PermutationOrbitInventory vertices permutation = PermutationOrbitInventory target canonical :=
    inventory.trans (numeric_cycle_profile_permutation_inventory profile).symm
  let labels := actualCycleInventoryConjugacy vertices target permutation canonical compatible
  let atlas : PermutationCycleAtlas permutation (numericCycleProfileIndexLength profile)
      (numeric_cycle_profile_index_positive profile) := {
    labels := labels
    commutes := actual_cycle_inventory_conjugacy_commutes vertices target permutation canonical compatible }
  rw [unrestricted_graph_fixed_native_exponent vertices loops permutation
    (numericCycleProfileIndexListing profile) (numericCycleProfileIndexLength profile)
    (numeric_cycle_profile_index_positive profile) atlas]
  unfold unrestrictedGraphCICell
  rw [unrestricted_graph_source_exponent_model]
  rfl

theorem unrestricted_graph_ci_whole_class_cell (vertices : FiniteListing V) (loops : Bool)
    (permutation : LabelIso V V) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    unrestrictedGraphCICell loops profile = permutationCycleInventoryWeight vertices profile.multiplicity *
      (rootedGraphInvariantListing vertices (fun E => if loops then True else Loopless E) permutation).elements.length := by
  rw [permutation_inventory_weight_arithmetic_model vertices permutation profile inventory]
  exact unrestricted_graph_ci_fixed_cell vertices loops permutation profile inventory

def unrestrictedGraphCITable (loops : Bool) (n : Nat) : List (List Nat × Nat) :=
  (oeisArithmeticCyclePartitionListing n).elements.map (fun partition =>
    (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition),
      unrestrictedGraphCICell loops (cyclePartitionNumericProfile n partition)))

theorem unrestricted_graph_ci_table_covers (loops : Bool) (n : Nat) (partition : CyclePartition n) :
    (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition),
      unrestrictedGraphCICell loops (cyclePartitionNumericProfile n partition)) ∈ unrestrictedGraphCITable loops n :=
  List.mem_map.mpr ⟨partition, (oeisArithmeticCyclePartitionListing n).complete partition, rfl⟩

theorem unrestricted_graph_ci_table_sound (loops : Bool) (n : Nat) (cell : List Nat × Nat)
    (member : cell ∈ unrestrictedGraphCITable loops n) :
    ∃ partition : CyclePartition n,
      cell.fst = unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition) ∧
      cell.snd = unrestrictedGraphCICell loops (cyclePartitionNumericProfile n partition) ∧
      cell.fst.sum = n ∧ (∀ a, a ∈ cell.fst → 0 < a) := by
  obtain ⟨partition, _, same⟩ := List.mem_map.mp member
  cases same
  exact ⟨partition, rfl, rfl,
    (unrestricted_profile_word_weight _).trans (cycle_partition_numeric_profile_weight n partition),
    unrestricted_profile_word_positive _⟩

def unrestrictedGraphCIQuery (loops : Bool) (n : Nat) (key : List Nat) : Nat :=
  (((unrestrictedGraphCITable loops n).find? (fun cell => cell.fst == key)).map Prod.snd).getD 0

theorem unrestricted_graph_ci_table_getter (loops : Bool) (n : Nat) (partition : CyclePartition n) :
    unrestrictedGraphCIQuery loops n (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition)) =
      unrestrictedGraphCICell loops (cyclePartitionNumericProfile n partition) := by
  let key := unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition)
  have present := unrestricted_graph_ci_table_covers loops n partition
  have someCell : ((unrestrictedGraphCITable loops n).find? (fun cell => cell.fst == key)).isSome = true :=
    List.find?_isSome.mpr ⟨_, present, by simp [key]⟩
  obtain ⟨cell, found⟩ := Option.isSome_iff_exists.mp someCell
  have member := List.mem_of_find?_eq_some found
  have hit : (cell.fst == key) = true :=
    List.find?_some (p := fun candidate : List Nat × Nat => candidate.fst == key) (a := cell) found
  have sameKey : cell.fst = key := beq_iff_eq.mp hit
  obtain ⟨other, first, second, _, _⟩ := unrestricted_graph_ci_table_sound loops n cell member
  have same := unrestricted_cycle_partition_word_injective n other partition (first.symm.trans sameKey)
  cases same
  unfold unrestrictedGraphCIQuery
  rw [found, Option.map_some, Option.getD_some, second]

theorem unrestricted_graph_ci_wrong_size_zero (loops : Bool) (n : Nat) (key : List Nat)
    (wrong : key.sum ≠ n) : unrestrictedGraphCIQuery loops n key = 0 := by
  have absent : ((unrestrictedGraphCITable loops n).find? (fun cell => cell.fst == key)) = none := by
    apply (List.find?_eq_none (p := fun cell : List Nat × Nat => cell.fst == key)
      (l := unrestrictedGraphCITable loops n)).mpr
    intro cell member hit
    have same : cell.fst = key := beq_iff_eq.mp hit
    have size := (unrestricted_graph_ci_table_sound loops n cell member).choose_spec.2.2.1
    exact wrong (same ▸ size)
  unfold unrestrictedGraphCIQuery
  rw [absent]
  rfl

end ReducibleFlow.Formal

