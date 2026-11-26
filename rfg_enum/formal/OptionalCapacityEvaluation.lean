module
public import WeightedOptionalQuotients

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev RetainedForestBlock {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (allowed : V → Prop) (root : ForestRoot forest) :=
  {v : V // allowed v ∧ owners.owner v = root.val}

noncomputable def retainedForestBlockListing (vertices : FiniteListing V)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (root : ForestRoot forest) :
    FiniteListing (RetainedForestBlock owners allowed root) := subtypeListing vertices _

noncomputable def retainedForestBlockMass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (root : ForestRoot forest) : Nat :=
  ((retainedForestBlockListing vertices owners allowed root).elements.map (fun v => mass v.val)).sum

def crossingSourceLabels {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (allowed : V → Prop)
    (quotient : ForestRoot forest → ForestRoot forest → Prop)
    (first second : ForestRoot forest) (different : first ≠ second) (edge : quotient first second) :
    LabelIso (QuotientArcSources owners allowed quotient (first, second))
      (RetainedForestBlock owners allowed first) where
  forward := fun source => ⟨source.val, source.property.1, source.property.2.1⟩
  backward := fun source => ⟨source.val, source.property.1, source.property.2, by
    intro same
    have owner : owners.owner source.val = second.val :=
      same.symm ▸ owners.fixed second.val second.property
    exact different (Subtype.ext (source.property.2.symm.trans owner)), Or.inr edge⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem crossing_quotient_source_mass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (quotient : ForestRoot forest → ForestRoot forest → Prop)
    (first second : ForestRoot forest) (different : first ≠ second) (edge : quotient first second) :
    ((quotientArcSourceListing vertices owners allowed quotient (first, second)).elements.map
      (fun source => mass source.val)).sum =
      retainedForestBlockMass vertices mass owners allowed first :=
  weighted_sum_relabel _ _ (crossingSourceLabels owners allowed quotient first second different edge)
    _ _ (fun _ => rfl)

def diagonalSourceLabels {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (allowed : V → Prop)
    (quotient : ForestRoot forest → ForestRoot forest → Prop) (root : ForestRoot forest) :
    LabelIso (QuotientArcSources owners allowed quotient (root, root))
      {v : RetainedForestBlock owners allowed root // v.val ≠ root.val} where
  forward := fun source => ⟨⟨source.val, source.property.1, source.property.2.1⟩, source.property.2.2.1⟩
  backward := fun source => ⟨source.val.val, source.val.property.1, source.val.property.2,
    source.property, Or.inl rfl⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem diagonal_quotient_source_mass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (quotient : ForestRoot forest → ForestRoot forest → Prop)
    (root : ForestRoot forest) (rootAllowed : allowed root.val) :
    ((quotientArcSourceListing vertices owners allowed quotient (root, root)).elements.map
      (fun source => mass source.val)).sum =
      retainedForestBlockMass vertices mass owners allowed root - mass root.val := by
  classical
  let block := retainedForestBlockListing vertices owners allowed root
  let blockRoot : RetainedForestBlock owners allowed root :=
    ⟨root.val, rootAllowed, owners.fixed root.val root.property⟩
  have transported := weighted_sum_relabel
    (quotientArcSourceListing vertices owners allowed quotient (root, root))
    (subtypeListing block (fun v => v.val ≠ root.val))
    (diagonalSourceLabels owners allowed quotient root)
    (fun source => mass source.val) (fun source => mass source.val.val) (fun _ => rfl)
  have rootMass := retained_mass_without_root block.nodup blockRoot (block.complete blockRoot)
    (fun source => mass source.val)
  have predicates : (fun source : RetainedForestBlock owners allowed root => source ≠ blockRoot) =
      (fun source => source.val ≠ root.val) := by
    funext source
    apply propext
    exact ⟨fun different same => different (Subtype.ext same),
      fun different same => different (congrArg Subtype.val same)⟩
  have filters := congrArg (fun P : RetainedForestBlock owners allowed root → Prop =>
    fun source => @decide (P source) (Classical.propDecidable _)) predicates
  rw [filters] at rootMass
  have filtered := @weighted_subtype_sum (RetainedForestBlock owners allowed root) block
    (fun source => source.val ≠ root.val) (fun _ => Classical.propDecidable _) (fun source => mass source.val)
  have filteredList := @filtered_weighted_sum (RetainedForestBlock owners allowed root) block.elements
    (fun source => source.val ≠ root.val) (fun _ => Classical.propDecidable _) (fun source => mass source.val)
  have split : ((subtypeListing block (fun source => source.val ≠ root.val)).elements.map
      (fun source => mass source.val.val)).sum + mass root.val =
      retainedForestBlockMass vertices mass owners allowed root := by
    rw [filtered, ← filteredList]
    exact rootMass
  rw [transported]
  omega

theorem absent_quotient_source_mass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (quotient : ForestRoot forest → ForestRoot forest → Prop)
    (first second : ForestRoot forest) (different : first ≠ second) (absent : ¬ quotient first second) :
    ((quotientArcSourceListing vertices owners allowed quotient (first, second)).elements.map
      (fun source => mass source.val)).sum = 0 := by
  have empty : (quotientArcSourceListing vertices owners allowed quotient (first, second)).elements = [] := by
    cases same : (quotientArcSourceListing vertices owners allowed quotient (first, second)).elements with
    | nil => rfl
    | cons source rest =>
      exact False.elim (source.property.2.2.2.elim different absent)
  rw [empty]
  rfl

/-- The fixed-quotient capacity is a product of return factors and
ordinary mass-capacity arc factors on the actual forest roots. -/
theorem fixed_optional_mass_evaluated [DecidableEq V] (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} {forest : ParentForest V selected} (owners : ForestOwners forest)
    (allowed : V → Prop) (rootsAllowed : ∀ r : ForestRoot forest, allowed r.val)
    (quotient : ForestRoot forest → ForestRoot forest → Prop)
    [DecidableRel quotient] (loopless : Loopless quotient) :
    ((fixedOptionalQuotientListing vertices owners allowed quotient).elements.map
      (fun optional => graphMassWeight vertices (fun v => 2 ^ mass v - 1) optional.val.val)).sum =
      ((optionalQuotientClasses vertices forest).elements.map (fun pair =>
        let total := retainedForestBlockMass vertices mass owners allowed pair.1
        if pair.1 = pair.2 then 2 ^ (total - mass pair.1.val)
        else if quotient pair.1 pair.2 then 2 ^ total - 1 else 1)).prod := by
  classical
  rw [fixed_optional_mass_power_sources vertices mass owners allowed quotient loopless]
  apply congrArg List.prod
  apply List.map_congr_left
  intro pair _
  dsimp only
  by_cases same : pair.1 = pair.2
  · rcases pair with ⟨first, second⟩
    dsimp only at same ⊢
    subst second
    rw [if_pos rfl, if_neg (loopless first),
      diagonal_quotient_source_mass vertices mass owners allowed quotient first (rootsAllowed first)]
  · rw [if_neg same]
    by_cases edge : quotient pair.1 pair.2
    · rw [if_pos edge, if_pos edge,
        crossing_quotient_source_mass vertices mass owners allowed quotient _ _ same edge]
    · rw [if_neg edge, if_neg edge,
        absent_quotient_source_mass vertices mass owners allowed quotient _ _ same edge]

end ReducibleFlow.Formal

