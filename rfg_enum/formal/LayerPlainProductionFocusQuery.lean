module
public import LayerProductionFixedFocusQuery
public import LayerRefinedProductionPlainMarginal
public import LayerRefinedProductionFocusRelabeling
public import LayerFocusShapeAdmissibleFamilies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- Plain native query uniformity follows from the literal complete
assembly/escape correspondence, with both portal conditions derived. -/
theorem layer_plain_production_memo_query_relabel [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) (allowed : C → Prop) (ret : Option F)
    (sourcePortals : ∀ vertex, ¬ allowed vertex → FocusHasChild first vertex)
    (targetPortals : ∀ vertex, ¬ allowed vertex → FocusHasChild second vertex) (key : Nat × Nat × Bool) :
    weightedTableLookup (layerPlainProductionMemoRootTable cones first.val
      (frees.elements.length - bitValue ret.isSome) ret.isSome) key =
      weightedTableLookup (layerPlainProductionMemoRootTable cones second.val
        (frees.elements.length - bitValue ret.isSome) ret.isSome) key := by
  rw [layer_plain_memo_root_fixed_focus_table cones frees first allowed ret sourcePortals,
    layer_plain_memo_root_fixed_focus_table cones frees second allowed ret targetPortals,
    ← fixed_focus_assembly_full_output_plain_marginal cones frees first allowed ret,
    ← fixed_focus_assembly_full_output_plain_marginal cones frees second allowed ret]
  apply weighted_table_lookup_observation_ext
  intro output
  rw [fixed_focus_assembly_full_output_lookup, fixed_focus_assembly_full_output_lookup]
  exact layer_refined_production_full_table_relabel cones frees labels first second carried allowed ret
    sourcePortals targetPortals output.fst output.snd

theorem layer_plain_production_code_portal_query_constant [DecidableEq C]
    (code : LayerFocusShapeCode) (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed up : C → Bool) (inside outside : Nat)
    (firstTarget secondTarget : PortalTargetSet cones (fun vertex => up vertex = true)
      (fun vertex => ¬ allowed vertex = true) inside outside)
    (first : FocusMarkedShapeFamily (layerFocusShapeForest code)
      (portalTargetTag (fun vertex => up vertex = true) firstTarget.val))
    (second : FocusMarkedShapeFamily (layerFocusShapeForest code)
      (portalTargetTag (fun vertex => up vertex = true) secondTarget.val))
    (ret : Option F) (key : Nat × Nat × Bool) :
    layerPlainProductionMaskedRootQuery cones first.val.val allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key =
      layerPlainProductionMaskedRootQuery cones second.val.val allowed up
        (frees.elements.length - bitValue ret.isSome) ret.isSome key := by
  obtain ⟨firstLabels, firstCarried⟩ := first.property.1
  obtain ⟨secondLabels, secondCarried⟩ := second.property.1
  let labels := firstLabels.symm.trans secondLabels
  have carried : transportForest labels first.val = second.val := by
    rw [transport_forest_composition, ← firstCarried, transport_forest_roundtrip, secondCarried]
  have firstPortals : ∀ vertex, ¬ allowed vertex = true → ∃ child, first.val.val child = some vertex :=
    fun vertex forbidden => (focus_portal_tag_targeted first.val _ firstTarget.val first.property.2 vertex).mpr
      (firstTarget.property.1 vertex forbidden)
  have secondPortals : ∀ vertex, ¬ allowed vertex = true → ∃ child, second.val.val child = some vertex :=
    fun vertex forbidden => (focus_portal_tag_targeted second.val _ secondTarget.val second.property.2 vertex).mpr
      (secondTarget.property.1 vertex forbidden)
  have firstUp : (fun vertex => first.val.val vertex = none) = (fun vertex => up vertex = true) :=
    funext (fun vertex => propext (focus_portal_tag_up first.val _ firstTarget.val first.property.2 vertex))
  have secondUp : (fun vertex => second.val.val vertex = none) = (fun vertex => up vertex = true) :=
    funext (fun vertex => propext (focus_portal_tag_up second.val _ secondTarget.val second.property.2 vertex))
  rw [layer_plain_production_masked_query_spec, layer_plain_production_masked_query_spec,
    ite_eq_left firstPortals, ite_eq_left secondPortals, ite_eq_left firstUp, ite_eq_left secondUp]
  exact layer_plain_production_memo_query_relabel cones frees labels first.val second.val carried
    (fun vertex => allowed vertex = true) ret firstPortals secondPortals key

theorem layer_plain_production_masked_query_inadmissible_zero [DecidableEq C]
    (cones : FiniteListing C) (forest : RootedFocusForest C) (allowed up : C → Bool)
    (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool)
    (rejected : ¬ LayerFocusShapeAdmissible allowed up forest) :
    layerPlainProductionMaskedRootQuery cones forest.val allowed up physical returnPresent key = 0 := by
  rw [layer_plain_production_masked_query_spec]
  by_cases portals : ∀ vertex, ¬ allowed vertex = true → ∃ child, forest.val child = some vertex
  · rw [ite_eq_left portals]
    have exits : ¬ (fun vertex => forest.val vertex = none) = (fun vertex => up vertex = true) :=
      fun exits => rejected ⟨portals, exits⟩
    exact ite_eq_right exits
  · exact ite_eq_right portals

theorem layer_plain_production_masked_all_focus [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (allowed up : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) :
    ((forestListing cones).elements.map (fun forest => layerPlainProductionMaskedRootQuery cones forest.val allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key)).sum =
      levelAssemblyExitMaskedTable cones frees (fun vertex => allowed vertex = true) ret (fun vertex => up vertex = true)
        (levelPlainDataWeight cones frees ret key) := by
  refine Eq.trans ?_ (layer_plain_memo_root_all_focus_table cones frees (fun vertex => allowed vertex = true) ret
    (fun vertex => up vertex = true) key)
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  exact layer_plain_production_masked_query_spec cones forest.val allowed up _ _ key

end ReducibleFlow.Formal

