module
public import ForestLeafSieve
public import WeightedPiSums

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev ParentForestCode (V : Type u) (selected : V → Prop) :=
  {parent : V → V // (∀ v, ¬ selected v → parent v = v) ∧
    Acyclic (fun a b => selected b ∧ a = parent b)}

def forestToCode {selected : V → Prop} (forest : ParentForest V selected) : ParentForestCode V selected :=
  ⟨forest.parent, forest.fixed, forest.acyclic⟩

def codeToForest {selected : V → Prop} (code : ParentForestCode V selected) : ParentForest V selected :=
  ⟨code.val, code.property.1, code.property.2⟩

theorem forest_code_forest {selected : V → Prop} (forest : ParentForest V selected) :
    codeToForest (forestToCode forest) = forest := by cases forest; rfl

theorem code_forest_code {selected : V → Prop} (code : ParentForestCode V selected) :
    forestToCode (codeToForest code) = code := rfl

def forestCodeLabels (selected : V → Prop) : LabelIso (ParentForest V selected) (ParentForestCode V selected) :=
  ⟨forestToCode, codeToForest, forest_code_forest, code_forest_code⟩

noncomputable def parentForestListing (vertices : FiniteListing V) (selected : V → Prop)
    (proper : ∃ root, ¬ selected root) : FiniteListing (ParentForest V selected) :=
  let codes : FiniteListing (ParentForestCode V selected) :=
    subtypeListing (functionListing vertices vertices (Classical.choose proper)) _
  listingFromCover (codes.elements.map codeToForest) (fun forest =>
    List.mem_map.mpr ⟨forestToCode forest, codes.complete _, forest_code_forest forest⟩)

abbrev StrongOptionalForest (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) :=
  {graph : QuotientOptionalGraph vertices forest //
    Strong (expandedForest (optionalRootForest forest graph.val))}

abbrev HeaderForestChoices (vertices : FiniteListing V) (selected : V → Prop) :=
  Sigma (fun forest : ParentForest V selected => StrongOptionalForest vertices forest)

noncomputable def headerForestChoicesListing (vertices : FiniteListing V)
    (selected : V → Prop) (proper : ∃ root, ¬ selected root) :
    FiniteListing (HeaderForestChoices vertices selected) :=
  sigmaListing (parentForestListing vertices selected proper) (strongOptionalForestListing vertices)

noncomputable def choicesHeaderForest (vertices : FiniteListing V) {selected : V → Prop}
    (choices : HeaderForestChoices vertices selected) : HeaderInverseForest vertices selected := by
  let data := optionalRootForest choices.fst choices.snd.val.val
  let owners := resolveForestOwners choices.fst vertices
  have strong : Strong (expandedForest data) := choices.snd.property
  have inverse := (forest_strong_iff vertices choices.fst owners (expanded_forest_compatible data)).mp strong
  have header : HasUnpointedHeader (ForestRootGraph (expandedForest data) owners) :=
    (Iff.of_eq (congrArg HasUnpointedHeader (forest_root_graph_optional data owners))).mpr choices.snd.val.property.2
  exact ⟨⟨data, inverse⟩, header⟩

noncomputable def headerForestChoices (vertices : FiniteListing V) {selected : V → Prop}
    (data : HeaderInverseForest vertices selected) : HeaderForestChoices vertices selected := by
  let raw := data.val.val
  let owners := resolveForestOwners raw.forest vertices
  let optional : OptionalRootRelation V selected := ⟨raw.optional, raw.rootTargets⟩
  have rootStrong : Strong (ForestRootGraph optional.val owners) :=
    (Iff.of_eq (congrArg Strong (forest_root_graph_optional raw owners))).mp data.val.property.1
  have rootHeader : HasUnpointedHeader (ForestRootGraph optional.val owners) :=
    (Iff.of_eq (congrArg HasUnpointedHeader (forest_root_graph_optional raw owners))).mp data.property
  let graph : QuotientOptionalGraph vertices raw.forest := ⟨optional, rootStrong, rootHeader⟩
  have strong : Strong (expandedForest (optionalRootForest raw.forest optional)) :=
    (compileInverseForest vertices data.val).property.2.1
  exact ⟨raw.forest, ⟨graph, strong⟩⟩

theorem choices_header_forest_choices (vertices : FiniteListing V) {selected : V → Prop}
    (choices : HeaderForestChoices vertices selected) :
    headerForestChoices vertices (choicesHeaderForest vertices choices) = choices := by
  cases choices
  rfl

theorem header_forest_choices_header (vertices : FiniteListing V) {selected : V → Prop}
    (data : HeaderInverseForest vertices selected) :
    choicesHeaderForest vertices (headerForestChoices vertices data) = data := by
  apply Subtype.ext
  apply Subtype.ext
  apply raw_inverse_forest_ext <;> rfl

noncomputable def headerForestChoiceLabels (vertices : FiniteListing V) (selected : V → Prop) :
    LabelIso (HeaderInverseForest vertices selected) (HeaderForestChoices vertices selected) :=
  ⟨headerForestChoices vertices, choicesHeaderForest vertices,
    header_forest_choices_header vertices, choices_header_forest_choices vertices⟩

theorem selected_mass_independent_forests (vertices : FiniteListing V) (capacity : V → Nat)
    (selected : V → Prop) (proper : ∃ root, ¬ selected root) :
    ((selectedHeaderGraphListing vertices selected).elements.map
      (fun graph => graphMassWeight vertices capacity graph.val.val)).sum =
      ((parentForestListing vertices selected proper).elements.map (fun forest =>
        forcedParentWeight vertices capacity forest *
          (((strongOptionalForestListing vertices forest).elements.map (fun graph =>
            graphMassWeight vertices capacity graph.val.val.val)).sum))).sum := by
  rw [selected_header_inverse_forest_mass vertices capacity selected proper]
  have transported := weighted_sum_relabel (headerInverseForestListing vertices selected proper)
    (headerForestChoicesListing vertices selected proper) (headerForestChoiceLabels vertices selected)
    (fun data => forcedParentWeight vertices capacity data.val.val.forest *
      graphMassWeight vertices capacity data.val.val.optional)
    (fun choices => forcedParentWeight vertices capacity choices.fst *
      graphMassWeight vertices capacity choices.snd.val.val.val) (fun _ => rfl)
  rw [transported]
  have split := weighted_sigma_sum (parentForestListing vertices selected proper)
    (strongOptionalForestListing vertices) (fun choices : HeaderForestChoices vertices selected =>
      forcedParentWeight vertices capacity choices.fst * graphMassWeight vertices capacity choices.snd.val.val.val)
  refine split.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  exact sum_map_mul_left_nat (strongOptionalForestListing vertices forest).elements
    (forcedParentWeight vertices capacity forest)
    (fun graph : StrongOptionalForest vertices forest => graphMassWeight vertices capacity graph.val.val.val)

end ReducibleFlow.Formal

