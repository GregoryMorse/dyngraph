module
public import MarkedForestLeafSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev TwoHeaderForestChoices (vertices : FiniteListing V) (selected : V → Prop)
    (a b : V) (unselectedA : ¬ selected a) (unselectedB : ¬ selected b) :=
  Sigma (fun forest : ParentForest V selected =>
    MarkedStrongOptionalForest vertices forest ⟨a, unselectedA⟩ ⟨b, unselectedB⟩)

noncomputable def twoHeaderForestChoicesListing (vertices : FiniteListing V) (selected : V → Prop)
    (a b : V) (unselectedA : ¬ selected a) (unselectedB : ¬ selected b) :
    FiniteListing (TwoHeaderForestChoices vertices selected a b unselectedA unselectedB) :=
  sigmaListing (parentForestListing vertices selected ⟨a, unselectedA⟩)
    (fun forest => markedStrongOptionalForestListing vertices forest ⟨a, unselectedA⟩ ⟨b, unselectedB⟩)

noncomputable def choicesTwoHeaderForest (vertices : FiniteListing V) {selected : V → Prop}
    {a b : V} {unselectedA : ¬ selected a} {unselectedB : ¬ selected b}
    (choices : TwoHeaderForestChoices vertices selected a b unselectedA unselectedB) :
    TwoHeaderInverseForest vertices selected a b unselectedA unselectedB := by
  let data := optionalRootForest choices.fst choices.snd.val.val
  let owners := resolveForestOwners choices.fst vertices
  have inverse := (forest_strong_iff vertices choices.fst owners (expanded_forest_compatible data)).mp
    choices.snd.property
  have headers : T1T2Collapse (ForestRootGraph (expandedForest data) owners) ⟨a, unselectedA⟩ ∧
      T1T2Collapse (ForestRootGraph (expandedForest data) owners) ⟨b, unselectedB⟩ :=
    (Iff.of_eq (congrArg (fun quotient : ForestRoot choices.fst → ForestRoot choices.fst → Prop =>
      T1T2Collapse quotient ⟨a, unselectedA⟩ ∧ T1T2Collapse quotient ⟨b, unselectedB⟩)
      (forest_root_graph_optional data owners))).mpr choices.snd.val.property.2
  exact ⟨⟨data, inverse⟩, headers⟩

noncomputable def twoHeaderForestChoices (vertices : FiniteListing V) {selected : V → Prop}
    {a b : V} {unselectedA : ¬ selected a} {unselectedB : ¬ selected b}
    (data : TwoHeaderInverseForest vertices selected a b unselectedA unselectedB) :
    TwoHeaderForestChoices vertices selected a b unselectedA unselectedB := by
  let raw := data.val.val
  let owners := resolveForestOwners raw.forest vertices
  let optional : OptionalRootRelation V selected := ⟨raw.optional, raw.rootTargets⟩
  have rootProperties : Strong (ForestRootGraph optional.val owners) ∧
      T1T2Collapse (ForestRootGraph optional.val owners) ⟨a, unselectedA⟩ ∧
      T1T2Collapse (ForestRootGraph optional.val owners) ⟨b, unselectedB⟩ :=
    (Iff.of_eq (congrArg (fun quotient => Strong quotient ∧
      T1T2Collapse quotient ⟨a, unselectedA⟩ ∧ T1T2Collapse quotient ⟨b, unselectedB⟩)
      (forest_root_graph_optional raw owners))).mp ⟨data.val.property.1, data.property⟩
  let graph : MarkedQuotientOptionalGraph vertices raw.forest ⟨a, unselectedA⟩ ⟨b, unselectedB⟩ :=
    ⟨optional, rootProperties⟩
  exact ⟨raw.forest, ⟨graph, (compileInverseForest vertices data.val).property.2.1⟩⟩

theorem choices_two_header_forest_choices (vertices : FiniteListing V) {selected : V → Prop}
    {a b : V} {unselectedA : ¬ selected a} {unselectedB : ¬ selected b}
    (choices : TwoHeaderForestChoices vertices selected a b unselectedA unselectedB) :
    twoHeaderForestChoices vertices (choicesTwoHeaderForest vertices choices) = choices := by
  cases choices
  rfl

theorem two_header_forest_choices_header (vertices : FiniteListing V) {selected : V → Prop}
    {a b : V} {unselectedA : ¬ selected a} {unselectedB : ¬ selected b}
    (data : TwoHeaderInverseForest vertices selected a b unselectedA unselectedB) :
    choicesTwoHeaderForest vertices (twoHeaderForestChoices vertices data) = data := by
  apply Subtype.ext
  apply Subtype.ext
  apply raw_inverse_forest_ext <;> rfl

noncomputable def twoHeaderForestChoiceLabels (vertices : FiniteListing V) (selected : V → Prop)
    (a b : V) (unselectedA : ¬ selected a) (unselectedB : ¬ selected b) :
    LabelIso (TwoHeaderInverseForest vertices selected a b unselectedA unselectedB)
      (TwoHeaderForestChoices vertices selected a b unselectedA unselectedB) :=
  ⟨twoHeaderForestChoices vertices, choicesTwoHeaderForest vertices,
    two_header_forest_choices_header vertices, choices_two_header_forest_choices vertices⟩

theorem selected_two_header_mass_independent_forests (vertices : FiniteListing V) (capacity : V → Nat)
    (selected : V → Prop) (a b : V) (unselectedA : ¬ selected a) (unselectedB : ¬ selected b) :
    ((selectedTwoHeaderGraphListing vertices selected a b).elements.map
      (fun graph => graphMassWeight vertices capacity graph.val.val)).sum =
      ((parentForestListing vertices selected ⟨a, unselectedA⟩).elements.map (fun forest =>
        forcedParentWeight vertices capacity forest *
          (((markedStrongOptionalForestListing vertices forest ⟨a, unselectedA⟩ ⟨b, unselectedB⟩).elements.map
            (fun graph => graphMassWeight vertices capacity graph.val.val.val)).sum))).sum := by
  rw [selected_two_header_inverse_forest_mass vertices capacity selected a b unselectedA unselectedB]
  have transported := weighted_sum_relabel (twoHeaderInverseForestListing vertices selected a b unselectedA unselectedB)
    (twoHeaderForestChoicesListing vertices selected a b unselectedA unselectedB)
    (twoHeaderForestChoiceLabels vertices selected a b unselectedA unselectedB)
    (fun data => forcedParentWeight vertices capacity data.val.val.forest *
      graphMassWeight vertices capacity data.val.val.optional)
    (fun choices => forcedParentWeight vertices capacity choices.fst *
      graphMassWeight vertices capacity choices.snd.val.val.val) (fun _ => rfl)
  rw [transported]
  have split := weighted_sigma_sum (parentForestListing vertices selected ⟨a, unselectedA⟩)
    (fun forest => markedStrongOptionalForestListing vertices forest ⟨a, unselectedA⟩ ⟨b, unselectedB⟩)
    (fun choices : TwoHeaderForestChoices vertices selected a b unselectedA unselectedB =>
      forcedParentWeight vertices capacity choices.fst * graphMassWeight vertices capacity choices.snd.val.val.val)
  refine split.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  exact sum_map_mul_left_nat (markedStrongOptionalForestListing vertices forest ⟨a, unselectedA⟩ ⟨b, unselectedB⟩).elements
    (forcedParentWeight vertices capacity forest)
    (fun graph => graphMassWeight vertices capacity graph.val.val.val)

end ReducibleFlow.Formal

