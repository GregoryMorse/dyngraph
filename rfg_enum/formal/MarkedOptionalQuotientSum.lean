module
public import MarkedForestLeafSieve
public import OptionalQuotientAggregation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev MarkedAllowedOptionalGraph (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (a b : ForestRoot forest) (allowed : V → Prop) :=
  {graph : MarkedQuotientOptionalGraph vertices forest a b // ∀ x y, graph.val.val x y → allowed x}

noncomputable def markedAllowedOptionalGraphListing (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (a b : ForestRoot forest) (allowed : V → Prop) :
    FiniteListing (MarkedAllowedOptionalGraph vertices forest a b allowed) :=
  subtypeListing (markedQuotientOptionalGraphListing vertices forest a b) _

abbrev MarkedOptionalQuotientChoices (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (a b : ForestRoot forest) (allowed : V → Prop) :=
  Sigma (fun quotient : TwoHeaderStrongGraph (ForestRoot forest) a b =>
    FixedOptionalQuotient (resolveForestOwners forest vertices) allowed quotient.val)

noncomputable def markedOptionalQuotientChoicesListing (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (a b : ForestRoot forest) (allowed : V → Prop) :
    FiniteListing (MarkedOptionalQuotientChoices vertices forest a b allowed) :=
  sigmaListing (twoHeaderStrongGraphListing (subtypeListing vertices (fun v => ¬ selected v)) a b)
    (fun quotient => fixedOptionalQuotientListing vertices (resolveForestOwners forest vertices) allowed quotient.val)

noncomputable def extractMarkedOptionalQuotient (vertices : FiniteListing V) {selected : V → Prop}
    {forest : ParentForest V selected} {a b : ForestRoot forest} {allowed : V → Prop}
    (graph : MarkedAllowedOptionalGraph vertices forest a b allowed) :
    MarkedOptionalQuotientChoices vertices forest a b allowed :=
  let quotient : TwoHeaderStrongGraph (ForestRoot forest) a b :=
    ⟨ForestRootGraph graph.val.val.val (resolveForestOwners forest vertices),
      fun _ edge => edge.1 rfl, graph.val.property⟩
  ⟨quotient, ⟨graph.val.val, graph.property, rfl⟩⟩

noncomputable def compileMarkedOptionalQuotient (vertices : FiniteListing V) {selected : V → Prop}
    {forest : ParentForest V selected} {a b : ForestRoot forest} {allowed : V → Prop}
    (choices : MarkedOptionalQuotientChoices vertices forest a b allowed) :
    MarkedAllowedOptionalGraph vertices forest a b allowed :=
  ⟨⟨choices.snd.val,
      (Iff.of_eq (congrArg (fun quotient => Strong quotient ∧ T1T2Collapse quotient a ∧ T1T2Collapse quotient b)
        choices.snd.property.2)).mpr choices.fst.property.2⟩,
    choices.snd.property.1⟩

theorem compile_extract_marked_optional_quotient (vertices : FiniteListing V) {selected : V → Prop}
    {forest : ParentForest V selected} {a b : ForestRoot forest} {allowed : V → Prop}
    (graph : MarkedAllowedOptionalGraph vertices forest a b allowed) :
    compileMarkedOptionalQuotient vertices (extractMarkedOptionalQuotient vertices graph) = graph := rfl

theorem extract_compile_marked_optional_quotient (vertices : FiniteListing V) {selected : V → Prop}
    {forest : ParentForest V selected} {a b : ForestRoot forest} {allowed : V → Prop}
    (choices : MarkedOptionalQuotientChoices vertices forest a b allowed) :
    extractMarkedOptionalQuotient vertices (compileMarkedOptionalQuotient vertices choices) = choices := by
  rcases choices with ⟨⟨quotient, loopless, strong, first, second⟩, ⟨optional, allowed, same⟩⟩
  cases same
  rfl

noncomputable def markedOptionalQuotientChoiceLabels (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (a b : ForestRoot forest) (allowed : V → Prop) :
    LabelIso (MarkedAllowedOptionalGraph vertices forest a b allowed)
      (MarkedOptionalQuotientChoices vertices forest a b allowed) :=
  ⟨extractMarkedOptionalQuotient vertices, compileMarkedOptionalQuotient vertices,
    compile_extract_marked_optional_quotient vertices, extract_compile_marked_optional_quotient vertices⟩

/-- Independent optional-arc capacities produce an actual smaller
two-header mass, with the prescribed roots retained and distinguished. -/
theorem marked_allowed_optional_mass_sum (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (a b : ForestRoot forest)
    (allowed : V → Prop) (rootsAllowed : ∀ r : ForestRoot forest, allowed r.val) :
    ((markedAllowedOptionalGraphListing vertices forest a b allowed).elements.map
      (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val.val.val)).sum =
      (((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun root =>
        2 ^ (retainedForestBlockMass vertices mass (resolveForestOwners forest vertices) allowed root - mass root.val))).prod) *
        twoHeaderGraphMass (subtypeListing vertices (fun v => ¬ selected v))
          (fun root => 2 ^ retainedForestBlockMass vertices mass (resolveForestOwners forest vertices) allowed root - 1) a b := by
  classical
  let owners := resolveForestOwners forest vertices
  let roots : FiniteListing (ForestRoot forest) := subtypeListing vertices (fun v => ¬ selected v)
  let total := retainedForestBlockMass vertices mass owners allowed
  let returns := (roots.elements.map (fun root => 2 ^ (total root - mass root.val))).prod
  let quotientWeight := fun graph : TwoHeaderStrongGraph (ForestRoot forest) a b =>
    graphMassWeight roots (fun root => 2 ^ total root - 1) graph.val
  have transported := weighted_sum_relabel (markedAllowedOptionalGraphListing vertices forest a b allowed)
    (markedOptionalQuotientChoicesListing vertices forest a b allowed)
    (markedOptionalQuotientChoiceLabels vertices forest a b allowed)
    (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val.val.val)
    (fun choices => graphMassWeight vertices (fun v => 2 ^ mass v - 1) choices.snd.val.val) (fun _ => rfl)
  have split := weighted_sigma_sum (twoHeaderStrongGraphListing roots a b)
    (fun quotient => fixedOptionalQuotientListing vertices owners allowed quotient.val)
    (fun choices : MarkedOptionalQuotientChoices vertices forest a b allowed =>
      graphMassWeight vertices (fun v => 2 ^ mass v - 1) choices.snd.val.val)
  have rows : ∀ quotient : TwoHeaderStrongGraph (ForestRoot forest) a b,
      ((fixedOptionalQuotientListing vertices owners allowed quotient.val).elements.map
        (fun optional => graphMassWeight vertices (fun v => 2 ^ mass v - 1) optional.val.val)).sum =
        returns * quotientWeight quotient := fun quotient =>
    fixed_optional_mass_quotient vertices mass owners allowed rootsAllowed quotient.val quotient.property.1
  refine transported.trans (split.trans ?_)
  change ((twoHeaderStrongGraphListing roots a b).elements.map (fun quotient =>
    ((fixedOptionalQuotientListing vertices owners allowed quotient.val).elements.map
      (fun optional => graphMassWeight vertices (fun v => 2 ^ mass v - 1) optional.val.val)).sum)).sum =
    returns * ((twoHeaderStrongGraphListing roots a b).elements.map quotientWeight).sum
  rw [show ((twoHeaderStrongGraphListing roots a b).elements.map (fun quotient =>
      ((fixedOptionalQuotientListing vertices owners allowed quotient.val).elements.map
        (fun optional => graphMassWeight vertices (fun v => 2 ^ mass v - 1) optional.val.val)).sum)).sum =
      ((twoHeaderStrongGraphListing roots a b).elements.map (fun quotient => returns * quotientWeight quotient)).sum
      from congrArg List.sum (List.map_congr_left (fun quotient _ => rows quotient))]
  exact sum_map_mul_left_nat _ _ _

end ReducibleFlow.Formal

