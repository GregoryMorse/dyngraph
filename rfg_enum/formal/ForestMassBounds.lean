module
public import OptionalCapacityEvaluation

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem sum_map_weight_le (labels : List V) (first second : V → Nat)
    (bounded : ∀ v, v ∈ labels → first v ≤ second v) :
    (labels.map first).sum ≤ (labels.map second).sum := by
  induction labels with
  | nil => exact Nat.le_refl 0
  | cons v labels ih =>
    exact Nat.add_le_add (bounded v List.mem_cons_self)
      (ih (fun x member => bounded x (List.mem_cons.mpr (Or.inr member))))

theorem retained_forest_mass_total (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) :
    ((subtypeListing vertices (fun v => ¬ selected v)).elements.map
      (retainedForestBlockMass vertices mass owners allowed)).sum =
      ((subtypeListing vertices allowed).elements.map (fun v => mass v.val)).sum := by
  classical
  let roots : FiniteListing (ForestRoot forest) := subtypeListing vertices (fun v => ¬ selected v)
  have rows : ∀ root : ForestRoot forest,
      retainedForestBlockMass vertices mass owners allowed root =
        (vertices.elements.map (fun v => if allowed v ∧ owners.owner v = root.val then mass v else 0)).sum :=
    fun root => weighted_subtype_sum vertices _ mass
  have byVertex : ∀ v : V,
      (roots.elements.map (fun root => if allowed v ∧ owners.owner v = root.val then mass v else 0)).sum =
        if allowed v then mass v else 0 := by
    intro v
    by_cases retained : allowed v
    · have terms : (fun root : ForestRoot forest =>
          if allowed v ∧ owners.owner v = root.val then mass v else 0) =
          (fun root => if root = vertexForestRoot owners v then mass v else 0) := by
        funext root
        have same : owners.owner v = root.val ↔ root = vertexForestRoot owners v :=
          ⟨fun equal => Subtype.ext equal.symm, fun equal => (congrArg Subtype.val equal).symm⟩
        simp only [retained, true_and, propext same]
      rw [terms, if_pos retained]
      exact sum_map_single_weight roots.nodup _ (roots.complete _) _
    · simp only [retained, false_and, if_false, sum_map_zero_weights]
  have expanded : (roots.elements.map (retainedForestBlockMass vertices mass owners allowed)).sum =
      (roots.elements.map (fun root =>
        (vertices.elements.map (fun v => if allowed v ∧ owners.owner v = root.val then mass v else 0)).sum)).sum :=
    congrArg List.sum (List.map_congr_left (fun root _ => rows root))
  refine expanded.trans ?_
  rw [sum_map_exchange]
  have regrouped : (vertices.elements.map (fun v =>
      (roots.elements.map (fun root => if allowed v ∧ owners.owner v = root.val then mass v else 0)).sum)).sum =
      (vertices.elements.map (fun v => if allowed v then mass v else 0)).sum :=
    congrArg List.sum (List.map_congr_left (fun v _ => byVertex v))
  exact regrouped.trans (weighted_subtype_sum vertices allowed mass).symm

theorem retained_forest_mass_bounded (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) :
    ((subtypeListing vertices (fun v => ¬ selected v)).elements.map
      (retainedForestBlockMass vertices mass owners allowed)).sum ≤ (vertices.elements.map mass).sum := by
  classical
  rw [retained_forest_mass_total, weighted_subtype_sum]
  apply sum_map_weight_le
  intro v _
  by_cases retained : allowed v <;> simp [retained]

theorem forest_root_count_split (vertices : FiniteListing V) (selected : V → Prop) :
    (subtypeListing vertices selected).elements.length +
      (subtypeListing vertices (fun v => ¬ selected v)).elements.length = vertices.elements.length := by
  have split := cardinality_predicate_split ⟨vertices⟩ selected
    ⟨subtypeListing vertices selected⟩ ⟨subtypeListing vertices (fun v => ¬ selected v)⟩
  rw [cardinality_from_listing _ vertices,
    cardinality_from_listing _ (subtypeListing vertices selected),
    cardinality_from_listing _ (subtypeListing vertices (fun v => ¬ selected v))] at split
  exact split.symm

theorem forest_quotient_fewer_vertices (vertices : FiniteListing V) (selected : V → Prop)
    (nonempty : ∃ v, selected v) :
    (subtypeListing vertices (fun v => ¬ selected v)).elements.length < vertices.elements.length := by
  obtain ⟨v, chosen⟩ := nonempty
  have member := (subtypeListing vertices selected).complete ⟨v, chosen⟩
  have positive : 0 < (subtypeListing vertices selected).elements.length := by
    cases same : (subtypeListing vertices selected).elements with
    | nil => rw [same] at member; cases member
    | cons head tail => simp only [List.length_cons]; omega
  have split := forest_root_count_split vertices selected
  omega

theorem nat_member_le_list_sum {n : Nat} {values : List Nat} (member : n ∈ values) : n ≤ values.sum := by
  induction values with
  | nil => cases member
  | cons a values ih =>
    rcases List.mem_cons.mp member with same | tail
    · rw [same, List.sum_cons]
      omega
    · have bounded := ih tail
      rw [List.sum_cons]
      omega

theorem retained_block_root_mass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (root : ForestRoot forest) (rootAllowed : allowed root.val) :
    mass root.val ≤ retainedForestBlockMass vertices mass owners allowed root := by
  let member : RetainedForestBlock owners allowed root :=
    ⟨root.val, rootAllowed, owners.fixed root.val root.property⟩
  exact nat_member_le_list_sum (List.mem_map.mpr
    ⟨member, (retainedForestBlockListing vertices owners allowed root).complete member, rfl⟩)

theorem retained_block_mass_positive (vertices : FiniteListing V) (mass : V → Nat)
    (positive : ∀ v, 0 < mass v)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (root : ForestRoot forest) (rootAllowed : allowed root.val) :
    0 < retainedForestBlockMass vertices mass owners allowed root :=
  Nat.lt_of_lt_of_le (positive root.val) (retained_block_root_mass vertices mass owners allowed root rootAllowed)

end ReducibleFlow.Formal

