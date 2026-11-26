module
public import OptionalQuotientAggregation
public import OuterForestSieve

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev AllowedOptionalGraph (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (allowed : V → Prop) :=
  {graph : QuotientOptionalGraph vertices forest // ∀ a b, graph.val.val a b → allowed a}

noncomputable def allowedOptionalGraphListing (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (allowed : V → Prop) :
    FiniteListing (AllowedOptionalGraph vertices forest allowed) :=
  subtypeListing (quotientOptionalGraphListing vertices forest) _

abbrev OptionalQuotientChoices (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (allowed : V → Prop) :=
  Sigma (fun quotient : SomewhereStrongGraph (ForestRoot forest) =>
    FixedOptionalQuotient (resolveForestOwners forest vertices) allowed quotient.val.val)

noncomputable def optionalQuotientChoicesListing (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (allowed : V → Prop) :
    FiniteListing (OptionalQuotientChoices vertices forest allowed) :=
  sigmaListing (somewhereStrongGraphListing (subtypeListing vertices (fun v => ¬ selected v)))
    (fun quotient => fixedOptionalQuotientListing vertices (resolveForestOwners forest vertices) allowed quotient.val.val)

noncomputable def extractOptionalQuotient (vertices : FiniteListing V) {selected : V → Prop}
    {forest : ParentForest V selected} {allowed : V → Prop}
    (graph : AllowedOptionalGraph vertices forest allowed) : OptionalQuotientChoices vertices forest allowed :=
  let quotient : SomewhereStrongGraph (ForestRoot forest) :=
    ⟨⟨ForestRootGraph graph.val.val.val (resolveForestOwners forest vertices), graph.val.property.1,
      fun _ edge => edge.1 rfl⟩, graph.val.property.2⟩
  ⟨quotient, ⟨graph.val.val, graph.property, rfl⟩⟩

noncomputable def compileOptionalQuotient (vertices : FiniteListing V) {selected : V → Prop}
    {forest : ParentForest V selected} {allowed : V → Prop}
    (choices : OptionalQuotientChoices vertices forest allowed) : AllowedOptionalGraph vertices forest allowed :=
  ⟨⟨choices.snd.val,
      (Iff.of_eq (congrArg Strong choices.snd.property.2)).mpr choices.fst.val.property.1,
      (Iff.of_eq (congrArg HasUnpointedHeader choices.snd.property.2)).mpr choices.fst.property⟩,
    choices.snd.property.1⟩

theorem compile_extract_optional_quotient (vertices : FiniteListing V) {selected : V → Prop}
    {forest : ParentForest V selected} {allowed : V → Prop}
    (graph : AllowedOptionalGraph vertices forest allowed) :
    compileOptionalQuotient vertices (extractOptionalQuotient vertices graph) = graph := rfl

theorem extract_compile_optional_quotient (vertices : FiniteListing V) {selected : V → Prop}
    {forest : ParentForest V selected} {allowed : V → Prop}
    (choices : OptionalQuotientChoices vertices forest allowed) :
    extractOptionalQuotient vertices (compileOptionalQuotient vertices choices) = choices := by
  rcases choices with ⟨⟨⟨quotient, strong, loopless⟩, header⟩, ⟨optional, allowed, same⟩⟩
  cases same
  rfl

noncomputable def optionalQuotientChoiceLabels (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (allowed : V → Prop) :
    LabelIso (AllowedOptionalGraph vertices forest allowed) (OptionalQuotientChoices vertices forest allowed) :=
  ⟨extractOptionalQuotient vertices, compileOptionalQuotient vertices,
    compile_extract_optional_quotient vertices, extract_compile_optional_quotient vertices⟩

/-- Sum over actual strong valid-header root quotients after the
optional-arc capacities have been evaluated, without assuming a
recurrence value for those smaller graphs. -/
theorem allowed_optional_mass_sum (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (allowed : V → Prop)
    (rootsAllowed : ∀ r : ForestRoot forest, allowed r.val) :
    ((allowedOptionalGraphListing vertices forest allowed).elements.map
      (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val.val.val)).sum =
      (((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun root =>
        2 ^ (retainedForestBlockMass vertices mass (resolveForestOwners forest vertices) allowed root - mass root.val))).prod) *
      unpointedHeaderMass (subtypeListing vertices (fun v => ¬ selected v))
        (fun root => 2 ^ retainedForestBlockMass vertices mass (resolveForestOwners forest vertices) allowed root - 1) := by
  classical
  let owners := resolveForestOwners forest vertices
  let roots : FiniteListing (ForestRoot forest) := subtypeListing vertices (fun v => ¬ selected v)
  let total := retainedForestBlockMass vertices mass owners allowed
  let returns := (roots.elements.map (fun root => 2 ^ (total root - mass root.val))).prod
  let quotientWeight := fun graph : SomewhereStrongGraph (ForestRoot forest) =>
    graphMassWeight roots (fun root => 2 ^ total root - 1) graph.val.val
  have transported := weighted_sum_relabel (allowedOptionalGraphListing vertices forest allowed)
    (optionalQuotientChoicesListing vertices forest allowed) (optionalQuotientChoiceLabels vertices forest allowed)
    (fun graph => graphMassWeight vertices (fun v => 2 ^ mass v - 1) graph.val.val.val)
    (fun choices => graphMassWeight vertices (fun v => 2 ^ mass v - 1) choices.snd.val.val)
    (fun _ => rfl)
  have split := weighted_sigma_sum (somewhereStrongGraphListing roots)
    (fun quotient => fixedOptionalQuotientListing vertices owners allowed quotient.val.val)
    (fun choices : OptionalQuotientChoices vertices forest allowed =>
      graphMassWeight vertices (fun v => 2 ^ mass v - 1) choices.snd.val.val)
  have rows : ∀ quotient : SomewhereStrongGraph (ForestRoot forest),
      ((fixedOptionalQuotientListing vertices owners allowed quotient.val.val).elements.map
        (fun optional => graphMassWeight vertices (fun v => 2 ^ mass v - 1) optional.val.val)).sum =
        returns * quotientWeight quotient := fun quotient =>
      fixed_optional_mass_quotient vertices mass owners allowed rootsAllowed quotient.val.val quotient.val.property.2
  refine transported.trans (split.trans ?_)
  change ((somewhereStrongGraphListing roots).elements.map (fun quotient =>
    ((fixedOptionalQuotientListing vertices owners allowed quotient.val.val).elements.map
      (fun optional => graphMassWeight vertices (fun v => 2 ^ mass v - 1) optional.val.val)).sum)).sum =
    returns * ((somewhereStrongGraphListing roots).elements.map quotientWeight).sum
  rw [show ((somewhereStrongGraphListing roots).elements.map (fun quotient =>
      ((fixedOptionalQuotientListing vertices owners allowed quotient.val.val).elements.map
        (fun optional => graphMassWeight vertices (fun v => 2 ^ mass v - 1) optional.val.val)).sum)).sum =
      ((somewhereStrongGraphListing roots).elements.map (fun quotient => returns * quotientWeight quotient)).sum
      from congrArg List.sum (List.map_congr_left (fun quotient _ => rows quotient))]
  exact sum_map_mul_left_nat _ _ _

end ReducibleFlow.Formal

