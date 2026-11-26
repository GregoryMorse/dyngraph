module
public import LayerFutureKeys
public import LayerPlainTerminalWeight

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

abbrev LayerTrackedEscapeBits (value : LayerTrackedValues F) :=
  {escape : F → Bool // ∀ f, value.degree f = 0 → escape f = true}

noncomputable def layerTrackedEscapeListing (frees : FiniteListing F) (value : LayerTrackedValues F) :
    FiniteListing (LayerTrackedEscapeBits value) := subtypeListing (functionListing frees boolListing false) _

def layerTrackedEscapeFunctionLabels (labels : LabelIso F G) : LabelIso (F → Bool) (G → Bool) where
  forward escape g := escape (labels.backward g)
  backward escape f := escape (labels.forward f)
  left_inverse escape := by funext f; exact congrArg escape (labels.left_inverse f)
  right_inverse escape := by funext g; exact congrArg escape (labels.right_inverse g)

def layerTrackedEscapeLabels (labels : LabelIso F G)
    (first : LayerTrackedValues F) (second : LayerTrackedValues G)
    (same : LayerTrackedValuesMatch labels first second) :
    LabelIso (LayerTrackedEscapeBits first) (LayerTrackedEscapeBits second) :=
  markedSubtypeLabels (layerTrackedEscapeFunctionLabels labels) _ _ (by
    intro escape
    constructor
    · intro rule f zero
      have forced := rule (labels.forward f) ((same.degree f).trans zero)
      change escape (labels.backward (labels.forward f)) = true at forced
      rw [labels.left_inverse] at forced
      exact forced
    · intro rule g zero
      have originalZero := (same.degree (labels.backward g)).symm.trans
        ((congrArg second.degree (labels.right_inverse g)).trans zero)
      exact rule (labels.backward g) originalZero)

noncomputable def layerTrackedEscapeCoverLabels (value : LayerTrackedValues F) :
    LabelIso (LayerTrackedEscapeBits value) (CoverPredicate (fun f => value.degree f = 0)) where
  forward escape := ⟨fun f => escape.val f = true, escape.property⟩
  backward cover := ⟨fun f => decide (cover.val f), fun f zero => decide_eq_true (cover.property f zero)⟩
  left_inverse escape := by
    apply Subtype.ext
    funext f
    cases bit : escape.val f <;> simp [bit]
  right_inverse cover := Subtype.ext (funext (fun f => propext (by simp)))

theorem layer_tracked_escape_count (frees : FiniteListing F) (value : LayerTrackedValues F) :
    finiteCardinality ⟨layerTrackedEscapeListing frees value⟩ = layerTrackedPlainTerminalWeight frees value := by
  let labels := layerTrackedEscapeCoverLabels value
  rw [cardinality_bijection _ ⟨coverPredicateListing frees (fun f => value.degree f = 0)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse,
    cover_predicate_count frees (fun f => value.degree f = 0)]
  have split := selection_size_complement frees.elements (fun f => value.degree f = 0)
  change selectionSize frees.elements (fun f => value.degree f ≠ 0) +
    selectionSize frees.elements (fun f => value.degree f = 0) = frees.elements.length at split
  unfold layerTrackedPlainTerminalWeight
  congr 1
  omega

noncomputable def layerTrackedPlainKey (frees : FiniteListing F) (value : LayerTrackedValues F) : Nat × Nat × Bool :=
  (value.direct, layerTrackedReturnIndegree frees value, decide (value.returnDirect ≠ 0))

noncomputable def layerTrackedFreeKey (value : LayerTrackedValues F) (escape : LayerTrackedEscapeBits value)
    (f : F) : Nat × Bool :=
  (value.degree f + bitValue (escape.val f), decide (value.returnShots f ≠ 0))

noncomputable def layerTrackedRefinedHistogram (frees : FiniteListing F)
    (value : LayerTrackedValues F) (escape : LayerTrackedEscapeBits value) : (Nat × Bool) → Nat :=
  fun tag => selectionSize frees.elements (fun f => layerTrackedFreeKey value escape f = tag)

theorem layer_tracked_plain_key_transport (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (labels : LabelIso F G) (first : LayerTrackedValues F) (second : LayerTrackedValues G)
    (same : LayerTrackedValuesMatch labels first second) :
    layerTrackedPlainKey firstFrees first = layerTrackedPlainKey secondFrees second := by
  unfold layerTrackedPlainKey
  rw [same.direct, same.returnDirect, layer_tracked_return_indegree_transport firstFrees secondFrees labels first second same]

theorem layer_tracked_free_key_transport (labels : LabelIso F G)
    (first : LayerTrackedValues F) (second : LayerTrackedValues G)
    (same : LayerTrackedValuesMatch labels first second) (escape : LayerTrackedEscapeBits first) (f : F) :
    layerTrackedFreeKey second ((layerTrackedEscapeLabels labels first second same).forward escape) (labels.forward f) =
      layerTrackedFreeKey first escape f := by
  change (second.degree (labels.forward f) + bitValue (escape.val (labels.backward (labels.forward f))),
    decide (second.returnShots (labels.forward f) ≠ 0)) = _
  rw [same.degree, same.returnShots, labels.left_inverse]
  rfl

theorem layer_tracked_refined_histogram_transport (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (labels : LabelIso F G) (first : LayerTrackedValues F) (second : LayerTrackedValues G)
    (same : LayerTrackedValuesMatch labels first second) (escape : LayerTrackedEscapeBits first) :
    layerTrackedRefinedHistogram firstFrees first escape =
      layerTrackedRefinedHistogram secondFrees second ((layerTrackedEscapeLabels labels first second same).forward escape) := by
  funext tag
  exact selection_size_marked_relabel firstFrees secondFrees labels _ _
    (fun f => by rw [layer_tracked_free_key_transport])

noncomputable def layerFuturePlainPathWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (path : LayerFuturePath plan layers) : Int :=
  let finalValue := layerFutureAccumulate cones frees layers plan value path
  if layerTrackedPlainKey frees finalValue = key then (layerTrackedPlainTerminalWeight frees finalValue : Int) else 0

noncomputable def layerFuturePlainTable (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F) (key : Nat × Nat × Bool) : Int :=
  ((layerFuturePathListing cones frees plan layers).elements.map
    (layerFuturePlainPathWeight cones frees layers plan value key)).sum

theorem layer_future_plain_path_weight_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue)
    (key : Nat × Nat × Bool) (path : LayerFuturePath first layers) :
    layerFuturePlainPathWeight cones firstFrees layers first firstValue key path =
      layerFuturePlainPathWeight cones secondFrees layers second secondValue key
        ((layerFuturePathLabels labels layers first second same).forward path) := by
  have finalSame := layer_future_accumulation_transport cones firstFrees secondFrees labels layers
    first second same firstValue secondValue values path
  unfold layerFuturePlainPathWeight
  dsimp only
  rw [layer_tracked_plain_key_transport firstFrees secondFrees labels _ _ finalSame,
    layer_tracked_plain_terminal_transport firstFrees secondFrees labels _ _ finalSame]

/-- Complete key-sensitive future-state sufficiency for the concrete
path family, including actual own-escape terminal multiplicity. -/
theorem layer_future_plain_table_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones firstFrees layers first firstValue key =
      layerFuturePlainTable cones secondFrees layers second secondValue key :=
  weighted_sum_relabel_integer _ _ (layerFuturePathLabels labels layers first second same) _ _
    (layer_future_plain_path_weight_transport cones firstFrees secondFrees labels layers
      first second same firstValue secondValue values key)

noncomputable def layerTrackedRefinedTerminalWeight (frees : FiniteListing F) (value : LayerTrackedValues F)
    (histogram : (Nat × Bool) → Nat) : Int :=
  ((layerTrackedEscapeListing frees value).elements.map (fun escape =>
    if layerTrackedRefinedHistogram frees value escape = histogram then (1 : Int) else 0)).sum

theorem layer_tracked_refined_terminal_weight_transport (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (labels : LabelIso F G) (first : LayerTrackedValues F) (second : LayerTrackedValues G)
    (same : LayerTrackedValuesMatch labels first second) (histogram : (Nat × Bool) → Nat) :
    layerTrackedRefinedTerminalWeight firstFrees first histogram =
      layerTrackedRefinedTerminalWeight secondFrees second histogram := by
  apply weighted_sum_relabel_integer _ _ (layerTrackedEscapeLabels labels first second same)
  intro escape
  rw [layer_tracked_refined_histogram_transport firstFrees secondFrees labels first second same escape]

noncomputable def layerFutureRefinedPathWeight (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) (path : LayerFuturePath plan layers) : Int :=
  let finalValue := layerFutureAccumulate cones frees layers plan value path
  if layerTrackedPlainKey frees finalValue = key then layerTrackedRefinedTerminalWeight frees finalValue histogram else 0

noncomputable def layerFutureRefinedTable (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  ((layerFuturePathListing cones frees plan layers).elements.map
    (layerFutureRefinedPathWeight cones frees layers plan value key histogram)).sum

theorem layer_future_refined_path_weight_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) (path : LayerFuturePath first layers) :
    layerFutureRefinedPathWeight cones firstFrees layers first firstValue key histogram path =
      layerFutureRefinedPathWeight cones secondFrees layers second secondValue key histogram
        ((layerFuturePathLabels labels layers first second same).forward path) := by
  have finalSame := layer_future_accumulation_transport cones firstFrees secondFrees labels layers
    first second same firstValue secondValue values path
  unfold layerFutureRefinedPathWeight
  dsimp only
  rw [layer_tracked_plain_key_transport firstFrees secondFrees labels _ _ finalSame,
    layer_tracked_refined_terminal_weight_transport firstFrees secondFrees labels _ _ finalSame]

theorem layer_future_refined_table_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedTable cones firstFrees layers first firstValue key histogram =
      layerFutureRefinedTable cones secondFrees layers second secondValue key histogram :=
  weighted_sum_relabel_integer _ _ (layerFuturePathLabels labels layers first second same) _ _
    (layer_future_refined_path_weight_transport cones firstFrees secondFrees labels layers
      first second same firstValue secondValue values key histogram)

end ReducibleFlow.Formal

