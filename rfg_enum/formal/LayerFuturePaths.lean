module
public import LayerFutureSelections
public import EquivariantSourcePoolQuotientReindexing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

/-- A complete future consists of actual nonempty layer selections and
good incoming edge configurations, ending only when every node is placed.
The layer number indexes the object, rather than defining its count. -/
noncomputable def LayerFuturePath (plan : LayerPrefixPlan C F) : Nat → Type (max u w)
  | 0 => LayerCompletedPlacement plan
  | layers + 1 => Sigma (fun selected : LayerNextSelection plan =>
      LayerGoodNextConfiguration plan selected.val ×
        LayerFuturePath (layerSelectionSuccessor plan selected) layers)

noncomputable def layerFuturePathListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : (layers : Nat) → FiniteListing (LayerFuturePath plan layers)
  | 0 => layerCompletedPlacementListing plan
  | layers + 1 => sigmaListing (layerNextSelectionListing cones frees plan) (fun selected =>
      productListing (layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val)
        frees (LayerNextProfiles plan selected.val))
        (layerFuturePathListing cones frees (layerSelectionSuccessor plan selected) layers))

/-- The real one-layer correspondences iterate to a bijection of every
complete future, despite differing older absolute ranks. -/
noncomputable def layerFuturePathLabels (labels : LabelIso F G) :
    (layers : Nat) → (first : LayerPrefixPlan C F) → (second : LayerPrefixPlan C G) →
      LayerCohortStateMatch labels first second →
        LabelIso (LayerFuturePath first layers) (LayerFuturePath second layers)
  | 0, first, second, same => layerCompletedPlacementLabels labels first second same
  | layers + 1, first, second, same =>
      (sigmaFiberwiseLabels _ _ (fun selected : LayerNextSelection first =>
        productTransportLabels (layerSelectionConfigurationLabels labels first second same selected)
          (layerFuturePathLabels labels layers (layerSelectionSuccessor first selected)
            (layerSelectionSuccessor second ((layerNextSelectionLabels labels first second same).forward selected))
            (layer_selection_successor_match labels first second same selected)))).trans
        (dependentSigmaReindexLabels (layerNextSelectionLabels labels first second same)
          (fun selected => LayerGoodNextConfiguration second selected.val ×
            LayerFuturePath (layerSelectionSuccessor second selected) layers))

theorem layer_future_path_length_bound (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (path : LayerFuturePath plan layers) :
    layers ≤ layerPlacementRemaining (sumListing cones frees) plan.position := by
  induction layers generalizing plan with
  | zero => omega
  | succ layers ih =>
    have tailBound := ih (layerSelectionSuccessor plan path.fst) path.snd.snd
    have decrease := layer_prefix_next_nonempty_decreases cones frees plan path.fst.val
      path.fst.property.1 path.fst.property.2.1 path.fst.property.2.2
    change layerPlacementRemaining (sumListing cones frees)
      (layerSelectionSuccessor plan path.fst).position <
        layerPlacementRemaining (sumListing cones frees) plan.position at decrease
    omega

theorem layer_future_path_count_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (layers : Nat) :
    finiteCardinality ⟨layerFuturePathListing cones firstFrees first layers⟩ =
      finiteCardinality ⟨layerFuturePathListing cones secondFrees second layers⟩ :=
  cardinality_bijection _ _ (layerFuturePathLabels labels layers first second same).forward
    (layerFuturePathLabels labels layers first second same).backward
    (layerFuturePathLabels labels layers first second same).left_inverse
    (layerFuturePathLabels labels layers first second same).right_inverse

theorem layer_future_path_weighted_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (layers : Nat)
    (weight : LayerFuturePath second layers → Int) :
    ((layerFuturePathListing cones firstFrees first layers).elements.map
      (fun path => weight ((layerFuturePathLabels labels layers first second same).forward path))).sum =
      ((layerFuturePathListing cones secondFrees second layers).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (layerFuturePathLabels labels layers first second same)
    _ weight (fun _ => rfl)

abbrev LayerBoundedFuturePath (plan : LayerPrefixPlan C F) (bound : Nat) :=
  Sigma (fun layers : Fin (bound + 1) => LayerFuturePath plan layers.val)

noncomputable def layerBoundedFuturePathListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (bound : Nat) : FiniteListing (LayerBoundedFuturePath plan bound) :=
  sigmaListing (finListing (bound + 1)) (fun layers => layerFuturePathListing cones frees plan layers.val)

noncomputable def layerBoundedFuturePathLabels (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (bound : Nat) :
    LabelIso (LayerBoundedFuturePath first bound) (LayerBoundedFuturePath second bound) :=
  sigmaFiberwiseLabels _ _ (fun layers : Fin (bound + 1) =>
    layerFuturePathLabels labels layers.val first second same)

theorem layer_bounded_future_path_count_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (bound : Nat) :
    finiteCardinality ⟨layerBoundedFuturePathListing cones firstFrees first bound⟩ =
      finiteCardinality ⟨layerBoundedFuturePathListing cones secondFrees second bound⟩ :=
  cardinality_bijection _ _ (layerBoundedFuturePathLabels labels first second same bound).forward
    (layerBoundedFuturePathLabels labels first second same bound).backward
    (layerBoundedFuturePathLabels labels first second same bound).left_inverse
    (layerBoundedFuturePathLabels labels first second same bound).right_inverse

theorem layer_bounded_future_path_complete (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (bound : Nat)
    (enough : layerPlacementRemaining (sumListing cones frees) plan.position ≤ bound)
    (layers : Nat) (path : LayerFuturePath plan layers) :
    ∃ bounded : LayerBoundedFuturePath plan bound, bounded.fst.val = layers := by
  have within := layer_future_path_length_bound cones frees layers plan path
  exact ⟨⟨⟨layers, by omega⟩, path⟩, rfl⟩

/-- This identity enumerates concrete edge choices and complete tails;
population-cell compression is a separate remaining obligation. -/
theorem layer_future_path_count_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (layers : Nat) :
    finiteCardinality ⟨layerFuturePathListing cones frees plan (layers + 1)⟩ =
      ((layerNextSelectionListing cones frees plan).elements.map (fun selected =>
        finiteCardinality ⟨layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val)
          frees (LayerNextProfiles plan selected.val)⟩ *
        finiteCardinality ⟨layerFuturePathListing cones frees (layerSelectionSuccessor plan selected) layers⟩)).sum := by
  rw [cardinality_from_listing]
  change (sigmaListing (layerNextSelectionListing cones frees plan) (fun selected =>
    productListing (layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val)
      frees (LayerNextProfiles plan selected.val))
      (layerFuturePathListing cones frees (layerSelectionSuccessor plan selected) layers))).elements.length = _
  change (listSigma (layerNextSelectionListing cones frees plan).elements (fun selected =>
    (productListing (layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val)
      frees (LayerNextProfiles plan selected.val))
      (layerFuturePathListing cones frees (layerSelectionSuccessor plan selected) layers)).elements)).length = _
  rw [listSigma_length]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [cardinality_from_listing _ (layerGoodConfigurationListing
    (layerNextTargetListing cones frees selected.val) frees (LayerNextProfiles plan selected.val)),
    cardinality_from_listing _ (layerFuturePathListing cones frees (layerSelectionSuccessor plan selected) layers)]
  exact listProduct_length _ _

end ReducibleFlow.Formal

