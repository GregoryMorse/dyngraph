module
public import LayerProductionAllocatedPortalValue
public import LayerPlainProductionFocusQuery
public import LayerRefinedProductionGeneratedOrbitQuery
public import LayerProductionSourceEvaluator

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_plain_production_represented_shape_portal_value [DecidableEq C]
    (size : Nat) (code : LayerFocusShapeCode) (generated : code ∈ layerFocusShapeCodes size)
    (cones : FiniteListing C) (frees : FiniteListing F) (allowed up : C → Bool)
    (ret : Option F) (key : Nat × Nat × Bool) :
    ((layerFocusShapeRepresentedForestListing cones code).elements.map (fun forest =>
      layerPlainProductionMaskedRootQuery cones forest.val.val allowed up
        (frees.elements.length - bitValue ret.isSome) ret.isSome key)).sum =
      layerProductionAllocatedPortalValue code cones allowed up
        (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code)
        (fun forest => layerPlainProductionMaskedRootQuery cones forest.val allowed up
          (frees.elements.length - bitValue ret.isSome) ret.isSome key) := by
  classical
  let weight := fun forest : RootedFocusForest C => layerPlainProductionMaskedRootQuery cones forest.val allowed up
    (frees.elements.length - bitValue ret.isSome) ret.isSome key
  have restricted := weighted_subtype_sum_integer (layerFocusShapeRepresentedForestListing cones code)
    (fun forest => LayerFocusShapeAdmissible allowed up forest.val) (fun forest => weight forest.val)
  have sameWeight : ∀ forest : LayerFocusShapeRepresentedForest code C,
      (if LayerFocusShapeAdmissible allowed up forest.val then weight forest.val else 0) = weight forest.val := by
    intro forest
    by_cases accepted : LayerFocusShapeAdmissible allowed up forest.val
    · exact ite_eq_left accepted
    · exact (ite_eq_right accepted).trans
        (layer_plain_production_masked_query_inadmissible_zero cones forest.val allowed up
          (frees.elements.length - bitValue ret.isSome) ret.isSome key accepted).symm
  have unchanged := congrArg List.sum (List.map_congr_left
    (l := (layerFocusShapeRepresentedForestListing cones code).elements) (fun forest _ => sameWeight forest))
  exact unchanged.symm.trans (restricted.symm.trans
    ((layer_focus_shape_admissible_portal_sum cones code allowed up weight).trans
      (layer_production_allocated_portal_value size code generated cones allowed up
        (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code) weight
        (fun firstTarget secondTarget first second => layer_plain_production_code_portal_query_constant code cones frees
          allowed up _ _ firstTarget secondTarget first second ret key))))

/-- The native optimized plain outer loop calls the genuine plain memo
engine once per compatible generated shape, with exact native weights. -/
def layerPlainProductionGeneratedOrbitQuery [DecidableEq C] (cones : FiniteListing C)
    (allowed up : C → Bool) (physical : Nat) (returnPresent : Bool) (key : Nat × Nat × Bool) : Int :=
  ((layerFocusShapeCodes (cones.elements.length + 1)).map (fun code =>
    layerProductionAllocatedPortalValue code cones allowed up
      (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code)
      (fun forest => layerPlainProductionMaskedRootQuery cones forest.val allowed up physical returnPresent key))).sum

theorem layer_plain_production_generated_orbit_query_all_focus [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (allowed up : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) :
    ((forestListing cones).elements.map (fun forest => layerPlainProductionMaskedRootQuery cones forest.val allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key)).sum =
      layerPlainProductionGeneratedOrbitQuery cones allowed up
        (frees.elements.length - bitValue ret.isSome) ret.isSome key := by
  rw [layer_focus_shape_generated_forest_sum cones]
  apply congrArg List.sum
  apply List.map_congr_left
  intro code generated
  exact layer_plain_production_represented_shape_portal_value (cones.elements.length + 1) code generated
    cones frees allowed up ret key

/-- The complete native optimized plain evaluator equals the original
exit-keyed assembly table, for every size and every allowed/UP mask. -/
theorem layer_plain_production_generated_orbit_query_assembly [DecidableEq C] (cones : FiniteListing C)
    (frees : FiniteListing F) (allowed up : C → Bool) (ret : Option F) (key : Nat × Nat × Bool) :
    layerPlainProductionGeneratedOrbitQuery cones allowed up
      (frees.elements.length - bitValue ret.isSome) ret.isSome key =
      levelAssemblyExitMaskedTable cones frees (fun vertex => allowed vertex = true) ret (fun vertex => up vertex = true)
        (levelPlainDataWeight cones frees ret key) :=
  (layer_plain_production_generated_orbit_query_all_focus cones frees allowed up ret key).symm.trans
    (layer_plain_production_masked_all_focus cones frees allowed up ret key)

def layerProductionSourcePlainOrbitQuery {cones frees : Nat} (input : LayerProductionSourceInput cones frees)
    (upWord : List Bool) (width : upWord.length = cones) (key : Nat × Nat × Bool) : Int :=
  layerPlainProductionGeneratedOrbitQuery (finListing cones) (layerProductionSourceAllowed input)
    (layerProductionReadWord cones upWord width) (layerProductionSourcePhysical input) input.returnLabel.isSome key

theorem layer_production_source_plain_orbit_query {cones frees : Nat} (input : LayerProductionSourceInput cones frees)
    (upWord : List Bool) (width : upWord.length = cones) (key : Nat × Nat × Bool) :
    layerProductionSourcePlainOrbitQuery input upWord width key =
      levelAssemblyExitMaskedTable (finListing cones) (finListing frees)
        (fun vertex => layerProductionSourceAllowed input vertex = true) input.returnLabel
        (fun vertex => layerProductionReadWord cones upWord width vertex = true)
        (levelPlainDataWeight (finListing cones) (finListing frees) input.returnLabel key) := by
  have exactTable := layer_plain_production_generated_orbit_query_assembly (finListing cones) (finListing frees)
    (layerProductionSourceAllowed input) (layerProductionReadWord cones upWord width) input.returnLabel key
  rw [fin_listing_length] at exactTable
  exact exactTable

end ReducibleFlow.Formal

