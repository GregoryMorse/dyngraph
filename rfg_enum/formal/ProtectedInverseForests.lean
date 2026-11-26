module
public import ProtectedForestValidity
public import WeightedInverseForests

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def SelectedTwoHeaderGraph (V : Type u) (selected : V → Prop) (a b : V) :=
  {graph : SelectedStrongGraph V selected // T1T2Collapse graph.val a ∧ T1T2Collapse graph.val b}

def TwoHeaderInverseForest (vertices : FiniteListing V) (selected : V → Prop)
    (a b : V) (unselectedA : ¬ selected a) (unselectedB : ¬ selected b) :=
  {data : InverseForestFamily vertices selected //
    let quotient := ForestRootGraph (expandedForest data.val)
      (resolveForestOwners data.val.forest vertices)
    T1T2Collapse quotient ⟨a, unselectedA⟩ ∧ T1T2Collapse quotient ⟨b, unselectedB⟩}

theorem inverse_forest_two_header_iff (vertices : FiniteListing V) {selected : V → Prop}
    (data : InverseForestFamily vertices selected) (a b : V)
    (unselectedA : ¬ selected a) (unselectedB : ¬ selected b) :
    (T1T2Collapse (expandedForest data.val) a ∧ T1T2Collapse (expandedForest data.val) b) ↔
      (T1T2Collapse (ForestRootGraph (expandedForest data.val)
        (resolveForestOwners data.val.forest vertices)) ⟨a, unselectedA⟩ ∧
       T1T2Collapse (ForestRootGraph (expandedForest data.val)
        (resolveForestOwners data.val.forest vertices)) ⟨b, unselectedB⟩) :=
  compatible_forest_two_marks_iff vertices data.val.forest
    (resolveForestOwners data.val.forest vertices) (expanded_forest_compatible data.val)
    (expanded_forest_loopless data.val) (compileInverseForest vertices data).property.2.1
    a b unselectedA unselectedB

def compileTwoHeaderInverseForest (vertices : FiniteListing V) {selected : V → Prop}
    {a b : V} {unselectedA : ¬ selected a} {unselectedB : ¬ selected b}
    (data : TwoHeaderInverseForest vertices selected a b unselectedA unselectedB) :
    SelectedTwoHeaderGraph V selected a b :=
  ⟨compileInverseForest vertices data.val,
    (inverse_forest_two_header_iff vertices data.val a b unselectedA unselectedB).mpr data.property⟩

noncomputable def extractTwoHeaderInverseForest (vertices : FiniteListing V) {selected : V → Prop}
    {a b : V} (unselectedA : ¬ selected a) (unselectedB : ¬ selected b)
    (graph : SelectedTwoHeaderGraph V selected a b) :
    TwoHeaderInverseForest vertices selected a b unselectedA unselectedB := by
  let data := extractInverseForest vertices ⟨a, unselectedA⟩ graph.val
  have original : T1T2Collapse (expandedForest data.val) a ∧ T1T2Collapse (expandedForest data.val) b := by
    change T1T2Collapse (compileInverseForest vertices data).val a ∧
      T1T2Collapse (compileInverseForest vertices data).val b
    rw [compile_extract_inverse_forest]
    exact graph.property
  exact ⟨data, (inverse_forest_two_header_iff vertices data a b unselectedA unselectedB).mp original⟩

theorem compile_extract_two_header_inverse_forest (vertices : FiniteListing V) {selected : V → Prop}
    {a b : V} (unselectedA : ¬ selected a) (unselectedB : ¬ selected b)
    (graph : SelectedTwoHeaderGraph V selected a b) :
    compileTwoHeaderInverseForest vertices (extractTwoHeaderInverseForest vertices unselectedA unselectedB graph) =
      graph := Subtype.ext (compile_extract_inverse_forest vertices ⟨a, unselectedA⟩ graph.val)

theorem extract_compile_two_header_inverse_forest (vertices : FiniteListing V) {selected : V → Prop}
    {a b : V} {unselectedA : ¬ selected a} {unselectedB : ¬ selected b}
    (data : TwoHeaderInverseForest vertices selected a b unselectedA unselectedB) :
    extractTwoHeaderInverseForest vertices unselectedA unselectedB (compileTwoHeaderInverseForest vertices data) =
      data := Subtype.ext (extract_compile_inverse_forest vertices ⟨a, unselectedA⟩ data.val)

noncomputable def selectedTwoHeaderGraphListing (vertices : FiniteListing V) (selected : V → Prop) (a b : V) :
    FiniteListing (SelectedTwoHeaderGraph V selected a b) := subtypeListing (selectedStrongGraphListing vertices selected) _

noncomputable def twoHeaderInverseForestListing (vertices : FiniteListing V) (selected : V → Prop)
    (a b : V) (unselectedA : ¬ selected a) (unselectedB : ¬ selected b) :
    FiniteListing (TwoHeaderInverseForest vertices selected a b unselectedA unselectedB) :=
  subtypeListing (inverseForestListing vertices selected ⟨a, unselectedA⟩) _

theorem selected_two_header_inverse_forest_count (vertices : FiniteListing V) (selected : V → Prop)
    (a b : V) (unselectedA : ¬ selected a) (unselectedB : ¬ selected b) :
    finiteCardinality ⟨selectedTwoHeaderGraphListing vertices selected a b⟩ =
      finiteCardinality ⟨twoHeaderInverseForestListing vertices selected a b unselectedA unselectedB⟩ :=
  cardinality_bijection _ _ (extractTwoHeaderInverseForest vertices unselectedA unselectedB)
    (compileTwoHeaderInverseForest vertices)
    (compile_extract_two_header_inverse_forest vertices unselectedA unselectedB)
    (extract_compile_two_header_inverse_forest vertices)

/-- Weighted counting is transported through the actual graph/forest
inverse maps, retaining both prescribed header labels. -/
theorem selected_two_header_inverse_forest_mass (vertices : FiniteListing V) (capacity : V → Nat)
    (selected : V → Prop) (a b : V) (unselectedA : ¬ selected a) (unselectedB : ¬ selected b) :
    ((selectedTwoHeaderGraphListing vertices selected a b).elements.map
      (fun graph => graphMassWeight vertices capacity graph.val.val)).sum =
      ((twoHeaderInverseForestListing vertices selected a b unselectedA unselectedB).elements.map (fun data =>
        forcedParentWeight vertices capacity data.val.val.forest *
          graphMassWeight vertices capacity data.val.val.optional)).sum := by
  let labels : LabelIso (SelectedTwoHeaderGraph V selected a b)
      (TwoHeaderInverseForest vertices selected a b unselectedA unselectedB) :=
    ⟨extractTwoHeaderInverseForest vertices unselectedA unselectedB, compileTwoHeaderInverseForest vertices,
      compile_extract_two_header_inverse_forest vertices unselectedA unselectedB,
      extract_compile_two_header_inverse_forest vertices⟩
  apply weighted_sum_relabel _ _ labels
  intro graph
  change graphMassWeight vertices capacity graph.val.val =
    forcedParentWeight vertices capacity (extractRawInverseForest ⟨a, unselectedA⟩ graph.val).forest *
      graphMassWeight vertices capacity (extractRawInverseForest ⟨a, unselectedA⟩ graph.val).optional
  rw [← extract_expand_graph ⟨a, unselectedA⟩ graph.val]
  exact expanded_forest_mass_weight vertices capacity (extractRawInverseForest ⟨a, unselectedA⟩ graph.val)

end ReducibleFlow.Formal

