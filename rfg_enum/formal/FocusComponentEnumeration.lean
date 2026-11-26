module
public import FocusComponentChoices
public import UnrootedPartitionListings

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def focusParentDirect (forest : RootedFocusForest V) (direct : ForestDirectSet forest) :
    ParentForestDirectSet (focusParentForest forest) :=
  ⟨direct.val, fun v => (direct.property v).imp id ((focus_parent_branch_iff forest v).mpr)⟩

def parentDirectFocus (forest : RootedFocusForest V)
    (direct : ParentForestDirectSet (focusParentForest forest)) : ForestDirectSet forest :=
  ⟨direct.val, fun v => (direct.property v).imp id ((focus_parent_branch_iff forest v).mp)⟩

theorem focus_parent_direct_inverse (forest : RootedFocusForest V) (direct : ForestDirectSet forest) :
    parentDirectFocus forest (focusParentDirect forest direct) = direct := rfl

theorem parent_focus_direct_inverse (forest : RootedFocusForest V)
    (direct : ParentForestDirectSet (focusParentForest forest)) :
    focusParentDirect forest (parentDirectFocus forest direct) = direct := rfl

theorem focus_parent_direct_count (vertices : FiniteListing V) (forest : RootedFocusForest V) :
    finiteCardinality ⟨forestDirectListing vertices forest⟩ =
      finiteCardinality ⟨parentForestDirectListing vertices (focusParentForest forest)⟩ :=
  cardinality_bijection _ _ (focusParentDirect forest) (parentDirectFocus forest)
    (focus_parent_direct_inverse forest) (parent_focus_direct_inverse forest)

theorem focus_assembly_direct_sum (vertices : FiniteListing V) :
    finiteCardinality ⟨focusAssemblyListing vertices⟩ =
      ((forestListing vertices).elements.map (fun forest =>
        finiteCardinality ⟨forestDirectListing vertices forest⟩)).sum := by
  rw [cardinality_bijection ⟨focusAssemblyListing vertices⟩ ⟨forestPairListing vertices⟩ Subtype.val
    (focusAssemblyFromPair vertices) (focus_assembly_pair_assembly vertices) (fun _ => rfl)]
  exact cardinality_sigma (forestListing vertices)
    (fun forest => ⟨forestDirectListing vertices forest⟩) ⟨forestPairListing vertices⟩

noncomputable def globalParentForestListing (vertices : FiniteListing V) (base : V)
    (selected : V → Prop) : FiniteListing (ParentForest V selected) :=
  let codes : FiniteListing (ParentForestCode V selected) :=
    subtypeListing (functionListing vertices vertices base) _
  listingFromCover (codes.elements.map codeToForest) (fun forest =>
    List.mem_map.mpr ⟨forestToCode forest, codes.complete _, forest_code_forest forest⟩)

noncomputable def allParentForestsListing (vertices : FiniteListing V) (base : V) :
    FiniteListing (AllParentForests V) :=
  sigmaListing (predicateListing vertices.elements vertices.complete) (globalParentForestListing vertices base)

abbrev AllRootedForestChoices (V : Type u) :=
  Sigma (fun selected : V → Prop => RootedForestChoices V selected)

noncomputable def allParentComponents (vertices : FiniteListing V) (data : AllParentForests V) :
    AllRootedForestChoices V := ⟨data.fst, forestRootedChoices vertices data.snd⟩

def allComponentsParent (data : AllRootedForestChoices V) : AllParentForests V :=
  ⟨data.fst, rootedChoicesForest data.snd⟩

theorem all_parent_components_inverse (vertices : FiniteListing V) (data : AllParentForests V) :
    allComponentsParent (allParentComponents vertices data) = data := by
  rcases data with ⟨selected, forest⟩
  exact congrArg (Sigma.mk selected) (rooted_choices_forest_inverse vertices forest)

theorem all_components_parent_inverse (vertices : FiniteListing V) (data : AllRootedForestChoices V) :
    allParentComponents vertices (allComponentsParent data) = data := by
  rcases data with ⟨selected, choices⟩
  exact congrArg (Sigma.mk selected) (forest_rooted_choices_inverse vertices choices)

noncomputable def allParentComponentLabels (vertices : FiniteListing V) :
    LabelIso (AllParentForests V) (AllRootedForestChoices V) :=
  ⟨allParentComponents vertices, allComponentsParent,
    all_parent_components_inverse vertices, all_components_parent_inverse vertices⟩

noncomputable def globalRootedChoicesListing (vertices : FiniteListing V) (base : V)
    (selected : V → Prop) : FiniteListing (RootedForestChoices V selected) :=
  sigmaListing (globalRootAssignmentListing vertices base selected) (assignmentTreesListing vertices)

noncomputable def allRootedChoicesListing (vertices : FiniteListing V) (base : V) :
    FiniteListing (AllRootedForestChoices V) :=
  sigmaListing (predicateListing vertices.elements vertices.complete) (globalRootedChoicesListing vertices base)

theorem focus_assembly_parent_sum (vertices : FiniteListing V) (base : V) :
    finiteCardinality ⟨focusAssemblyListing vertices⟩ =
      ((allParentForestsListing vertices base).elements.map (fun data =>
        finiteCardinality ⟨parentForestDirectListing vertices data.snd⟩)).sum := by
  rw [focus_assembly_direct_sum]
  exact weighted_sum_relabel (forestListing vertices) (allParentForestsListing vertices base)
    (focusParentLabels V) (fun forest => finiteCardinality ⟨forestDirectListing vertices forest⟩)
    (fun data => finiteCardinality ⟨parentForestDirectListing vertices data.snd⟩)
    (focus_parent_direct_count vertices)

theorem focus_assembly_rooted_component_sum (vertices : FiniteListing V) (base : V) :
    finiteCardinality ⟨focusAssemblyListing vertices⟩ =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        ((globalRootAssignmentListing vertices base selected).elements.map (fun assignment =>
          ((assignmentTreesListing vertices assignment).elements.map (fun trees =>
            finiteCardinality ⟨parentForestDirectListing vertices (assignmentForest assignment trees)⟩)).sum)).sum)).sum := by
  rw [focus_assembly_parent_sum vertices base]
  have moved := weighted_sum_relabel (allParentForestsListing vertices base)
    (allRootedChoicesListing vertices base) (allParentComponentLabels vertices)
    (fun data => finiteCardinality ⟨parentForestDirectListing vertices data.snd⟩)
    (fun data => finiteCardinality ⟨parentForestDirectListing vertices (rootedChoicesForest data.snd)⟩)
    (fun data => congrArg (fun forest => finiteCardinality ⟨parentForestDirectListing vertices forest⟩)
      (rooted_choices_forest_inverse vertices data.snd).symm)
  refine moved.trans ?_
  unfold allRootedChoicesListing
  rw [weighted_sigma_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  exact weighted_sigma_sum (globalRootAssignmentListing vertices base selected)
    (assignmentTreesListing vertices) (fun data : RootedForestChoices V selected =>
      finiteCardinality ⟨parentForestDirectListing vertices (rootedChoicesForest data)⟩)

noncomputable def weightedFocusTreeCount (vertices : FiniteListing V) (h : V) : Nat :=
  ((rootedParentTreeListing vertices h).elements.map (fun tree =>
    finiteCardinality ⟨treeDirectListing vertices tree⟩)).sum

theorem assignment_weighted_component_count {selected : V → Prop} (vertices : FiniteListing V)
    (assignment : RootAssignment V selected) :
    ((assignmentTreesListing vertices assignment).elements.map (fun trees =>
      finiteCardinality ⟨parentForestDirectListing vertices (assignmentForest assignment trees)⟩)).sum =
      ((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
        weightedFocusTreeCount (assignmentBlockListing vertices assignment r)
          (assignmentBlockRoot assignment r))).prod := by
  have changed := congrArg List.sum (List.map_congr_left
    (l := (assignmentTreesListing vertices assignment).elements) (fun trees _ =>
      assignment_direct_choices_count vertices assignment trees))
  exact changed.trans (weighted_pi_sum_general (subtypeListing vertices (fun v => ¬ selected v))
    (fun r => rootedParentTreeListing (assignmentBlockListing vertices assignment r)
      (assignmentBlockRoot assignment r))
    (fun r tree => finiteCardinality ⟨treeDirectListing (assignmentBlockListing vertices assignment r) tree⟩))

/-- The actual weighted focus forest is an unordered assembly of independently
decorated rooted trees. This is a counting bijection, not a definition by an EGF. -/
theorem focus_assembly_component_product (vertices : FiniteListing V) (base : V) :
    finiteCardinality ⟨focusAssemblyListing vertices⟩ =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        ((globalRootAssignmentListing vertices base selected).elements.map (fun assignment =>
          ((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun r =>
            weightedFocusTreeCount (assignmentBlockListing vertices assignment r)
              (assignmentBlockRoot assignment r))).prod)).sum)).sum := by
  rw [focus_assembly_rooted_component_sum vertices base]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply congrArg List.sum
  apply List.map_congr_left
  intro assignment _
  exact assignment_weighted_component_count vertices assignment

end ReducibleFlow.Formal

