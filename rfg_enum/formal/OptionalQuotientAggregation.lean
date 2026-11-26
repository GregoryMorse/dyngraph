module
public import OptionalCapacityEvaluation

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w} {V : Type u}

theorem list_pair_weight_product (first : List A) (second : List B) (weight : A × B → Nat) :
    ((listProduct first second).map weight).prod =
      (first.map (fun a => (second.map (fun b => weight (a, b))).prod)).prod := by
  induction first with
  | nil => rfl
  | cons a first ih =>
    change (((second.map (fun b => (a, b))) ++ listProduct first second).map weight).prod = _
    simp only [List.map_append, List.prod_append, List.map_map, ih, List.map_cons, List.prod_cons]
    rfl

theorem diagonal_pair_weight_product [DecidableEq A] (labels : FiniteListing A) (weight : A → Nat) :
    ((productListing labels labels).elements.map
      (fun pair => if pair.1 = pair.2 then weight pair.1 else 1)).prod =
      (labels.elements.map weight).prod := by
  rw [show (productListing labels labels).elements = listProduct labels.elements labels.elements from rfl,
    list_pair_weight_product]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a _
  have terms : (fun b => if a = b then weight a else 1) =
      (fun b => if b = a then weight a else 1) := by
    funext b
    by_cases same : a = b <;> simp [same, Ne.symm]
  rw [terms]
  exact product_map_single labels.nodup a (labels.complete a) (weight a)

theorem graph_mass_weight_pair_indicator (vertices : FiniteListing V) (capacity : V → Nat)
    (E : V → V → Prop) [DecidableRel E] :
    graphMassWeight vertices capacity E =
      ((productListing vertices vertices).elements.map
        (fun pair => if E pair.1 pair.2 then capacity pair.1 else 1)).prod := by
  rw [graph_mass_weight_edges]
  exact weighted_subtype_product (productListing vertices vertices)
    (fun pair => E pair.1 pair.2) (fun pair => capacity pair.1)

/-- The whole independent optional-arc sum has exactly the manuscript's
mass-weighted root quotient and one free return factor per rooted block. -/
theorem fixed_optional_mass_quotient [DecidableEq V] (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (rootsAllowed : ∀ r : ForestRoot forest, allowed r.val)
    (quotient : ForestRoot forest → ForestRoot forest → Prop)
    [DecidableRel quotient] (loopless : Loopless quotient) :
    ((fixedOptionalQuotientListing vertices owners allowed quotient).elements.map
      (fun optional => graphMassWeight vertices (fun v => 2 ^ mass v - 1) optional.val.val)).sum =
      (((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun root =>
        2 ^ (retainedForestBlockMass vertices mass owners allowed root - mass root.val))).prod) *
      graphMassWeight (subtypeListing vertices (fun v => ¬ selected v))
        (fun root => 2 ^ retainedForestBlockMass vertices mass owners allowed root - 1) quotient := by
  classical
  let roots : FiniteListing (ForestRoot forest) := subtypeListing vertices (fun v => ¬ selected v)
  let total := retainedForestBlockMass vertices mass owners allowed
  let returns : ForestRoot forest → Nat := fun root => 2 ^ (total root - mass root.val)
  let capacities : ForestRoot forest → Nat := fun root => 2 ^ total root - 1
  rw [fixed_optional_mass_evaluated vertices mass owners allowed rootsAllowed quotient loopless]
  change ((productListing roots roots).elements.map (fun pair =>
      if pair.1 = pair.2 then returns pair.1 else
        if quotient pair.1 pair.2 then capacities pair.1 else 1)).prod =
      (roots.elements.map returns).prod * graphMassWeight roots capacities quotient
  have terms : ∀ pair : ForestRoot forest × ForestRoot forest,
      (if pair.1 = pair.2 then returns pair.1 else if quotient pair.1 pair.2 then capacities pair.1 else 1) =
        (if pair.1 = pair.2 then returns pair.1 else 1) *
          (if quotient pair.1 pair.2 then capacities pair.1 else 1) := by
    intro pair
    by_cases same : pair.1 = pair.2
    · have absent : ¬ quotient pair.1 pair.2 := fun edge => loopless pair.2 (same ▸ edge)
      simp only [if_pos same, if_neg absent, Nat.mul_one]
    · simp [same]
  rw [show ((productListing roots roots).elements.map (fun pair =>
      if pair.1 = pair.2 then returns pair.1 else if quotient pair.1 pair.2 then capacities pair.1 else 1)).prod =
      ((productListing roots roots).elements.map (fun pair =>
        (if pair.1 = pair.2 then returns pair.1 else 1) *
          (if quotient pair.1 pair.2 then capacities pair.1 else 1))).prod
      from congrArg List.prod (List.map_congr_left (fun pair _ => terms pair)),
    product_map_mul, diagonal_pair_weight_product,
    ← graph_mass_weight_pair_indicator roots capacities quotient]

end ReducibleFlow.Formal

