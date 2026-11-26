module
public import SingleReturnPointRows
public import LayerNextSourceRows
public import LevelAssemblyDegreeKeys
public import LayerPrefixClassUpdate
public import LayerOutgoingDegreeCells

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem level_nonphysical_nodes_unique (ret : Option F) (first second : Sum C F)
    (firstReturn : ¬ LevelPhysicalNode ret first) (secondReturn : ¬ LevelPhysicalNode ret second) :
    first = second := by
  cases first with
  | inl c => exact False.elim (firstReturn True.intro)
  | inr f =>
    cases second with
    | inl c => exact False.elim (secondReturn True.intro)
    | inr g =>
      have firstEq : ret = some f := Classical.not_not.mp firstReturn
      have secondEq : ret = some g := Classical.not_not.mp secondReturn
      exact congrArg Sum.inr (Option.some.inj (firstEq.symm.trans secondEq))

abbrev LayerCurrentSourceTargets (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F) :=
  {target : {v : Sum C F // selected v} //
    LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target}

noncomputable def layerCurrentSourceTargetListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F) :
    FiniteListing (LayerCurrentSourceTargets plan selected regimes f) :=
  subtypeListing (layerNextTargetListing cones frees selected)
    (LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f)

def LayerCurrentSourcePhysical (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (target : LayerCurrentSourceTargets plan selected regimes f) : Prop :=
  LevelPhysicalNode plan.ret target.val.val

theorem layer_current_source_unique_return (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F) :
    SingleReturnNormal (LayerCurrentSourcePhysical plan selected regimes f) := by
  intro first second firstReturn secondReturn
  apply Subtype.ext
  apply Subtype.ext
  exact level_nonphysical_nodes_unique plan.ret first.val.val second.val.val firstReturn secondReturn

/-- The return bit exists precisely when the actual current return
target is selected and allowed for this particular source/regime. -/
theorem layer_current_source_return_eligible (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F) :
    singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f) = true ↔
      ∃ r, plan.ret = some r ∧ ∃ chosen : selected (.inr r),
        LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f ⟨.inr r, chosen⟩ := by
  constructor
  · intro eligible
    obtain ⟨target, noPhysical⟩ := of_decide_eq_true eligible
    rcases target with ⟨⟨node, chosen⟩, allowed⟩
    cases node with
    | inl c => exact False.elim (noPhysical True.intro)
    | inr r => exact ⟨r, Classical.not_not.mp noPhysical, chosen, allowed⟩
  · rintro ⟨r, returnNode, chosen, allowed⟩
    apply decide_eq_true
    exact ⟨⟨⟨.inr r, chosen⟩, allowed⟩, fun ordinary => ordinary returnNode⟩

def layerCurrentPhysicalSourceTargetLabels (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F) :
    LabelIso {target : LayerCurrentSourceTargets plan selected regimes f //
      LayerCurrentSourcePhysical plan selected regimes f target}
      {target : {v : Sum C F // selected v} // LevelPhysicalNode plan.ret target.val ∧
        LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target} where
  forward := fun target => ⟨target.val.val, target.property, target.val.property⟩
  backward := fun target => ⟨⟨target.val, target.property.2⟩, target.property.1⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem layer_current_source_normal_target_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F) :
    (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
      (LayerCurrentSourcePhysical plan selected regimes f)).elements.length =
      selectionSize (layerNextTargetListing cones frees selected).elements
        (fun target => LevelPhysicalNode plan.ret target.val ∧
          LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target) := by
  let labels := layerCurrentPhysicalSourceTargetLabels plan selected regimes f
  have count := bijection_listing_length
    (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
      (LayerCurrentSourcePhysical plan selected regimes f))
    (subtypeListing (layerNextTargetListing cones frees selected)
      (fun target => LevelPhysicalNode plan.ret target.val ∧
        LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  simpa only [selection_size_listing] using count

theorem layer_current_previous_source_normal_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (active : 0 < plan.position (.inr f)) (previous : plan.position (.inr f) = plan.depth)
    (ordinary : plan.ret ≠ some f) :
    (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
      (LayerCurrentSourcePhysical plan selected regimes f)).elements.length =
      selectionSize (layerNextTargetListing cones frees selected).elements
        (fun target => LevelPhysicalNode plan.ret target.val ∧ layerRegimePreviousOpen (regimes target)) := by
  rw [layer_current_source_normal_target_count]
  have masks :
      (fun target => LevelPhysicalNode plan.ret target.val ∧
        LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target) =
      (fun target => LevelPhysicalNode plan.ret target.val ∧ layerRegimePreviousOpen (regimes target)) := by
    funext target
    apply propext
    exact and_congr Iff.rfl
      (layer_next_previous_source_allowed plan selected regimes f active previous ordinary target)
  rw [masks]

theorem layer_current_older_source_normal_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (active : 0 < plan.position (.inr f)) (older : plan.position (.inr f) < plan.depth)
    (ordinary : plan.ret ≠ some f) :
    (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
      (LayerCurrentSourcePhysical plan selected regimes f)).elements.length =
      selectionSize (layerNextTargetListing cones frees selected).elements
        (fun target => LevelPhysicalNode plan.ret target.val ∧ layerRegimeOlderOpen (regimes target)) := by
  rw [layer_current_source_normal_target_count]
  have masks :
      (fun target => LevelPhysicalNode plan.ret target.val ∧
        LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target) =
      (fun target => LevelPhysicalNode plan.ret target.val ∧ layerRegimeOlderOpen (regimes target)) := by
    funext target
    apply propext
    exact and_congr Iff.rfl
      (layer_next_older_source_allowed plan selected regimes f active older ordinary target)
  rw [masks]

noncomputable def layerCurrentSourceRowLabels (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F) :
    LabelIso (LayerCurrentSourceTargets plan selected regimes f → Prop)
      (LayerOutgoingRow
        {target : LayerCurrentSourceTargets plan selected regimes f //
          LayerCurrentSourcePhysical plan selected regimes f target}
        (singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f))) :=
  singleReturnSubsetRowLabels (LayerCurrentSourcePhysical plan selected regimes f)
    (layer_current_source_unique_return plan selected regimes f)

/-- The exact plain-class/return-shot cell coefficient now counts the
literal row of an actual next-layer eligible source. -/
theorem layer_current_source_tag_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (oldClass : Bool) (cell : Bool × Bool) :
    finiteCardinality ⟨tagFiberListing
      (predicateListing
        (layerCurrentSourceTargetListing cones frees plan selected regimes f).elements
        (layerCurrentSourceTargetListing cones frees plan selected regimes f).complete)
      (singleReturnSourceTag (LayerCurrentSourcePhysical plan selected regimes f) oldClass) cell⟩ =
      layerOutgoingCellCoefficient
        (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
          (LayerCurrentSourcePhysical plan selected regimes f))
        oldClass (singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f)) cell :=
  single_return_source_tag_count (layerCurrentSourceTargetListing cones frees plan selected regimes f)
    (LayerCurrentSourcePhysical plan selected regimes f)
    (layer_current_source_unique_return plan selected regimes f) oldClass cell

theorem layer_current_placed_return_ineligible (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f r : F)
    (returnNode : plan.ret = some r) (placed : 0 < plan.position (.inr r)) :
    singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f) = false := by
  cases shape : singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f) with
  | false => rfl
  | true =>
    obtain ⟨nextReturn, named, chosen, _⟩ :=
      (layer_current_source_return_eligible plan selected regimes f).mp shape
    have equal : r = nextReturn := Option.some.inj (returnNode.symm.trans named)
    subst nextReturn
    have zero := unplaced (.inr r) chosen
    omega

theorem layer_current_old_return_shot_ineligible (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (config : LayerGoodPrefixConfiguration plan) (f r : F) (returnNode : plan.ret = some r)
    (shot : layerPrefixReturnShotCount cones frees plan config f r ≠ 0) (source : F) :
    singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes source) = false := by
  have positive : 0 < layerPrefixReturnShotCount cones frees plan config f r := by omega
  obtain ⟨target, isReturn, _⟩ := (selection_size_positive_iff_exists
    (layerPlacedNodeListing cones frees plan)
    (fun target => target.val = .inr r ∧ (config.val target).val.freeSources f)).mp positive
  have placed : 0 < plan.position (.inr r) := isReturn ▸ target.property
  exact layer_current_placed_return_ineligible plan selected unplaced regimes source r returnNode placed


theorem layer_current_source_degree_tag_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (cell : Fin ((subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
      (LayerCurrentSourcePhysical plan selected regimes f)).elements.length + 1) × Bool) :
    finiteCardinality ⟨tagFiberListing
      (predicateListing
        (layerCurrentSourceTargetListing cones frees plan selected regimes f).elements
        (layerCurrentSourceTargetListing cones frees plan selected regimes f).complete)
      (singleReturnSourceDegreeTag (layerCurrentSourceTargetListing cones frees plan selected regimes f)
        (LayerCurrentSourcePhysical plan selected regimes f)) cell⟩ =
      layerOutgoingDegreeCoefficient
        (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected regimes f)
          (LayerCurrentSourcePhysical plan selected regimes f))
        (singleReturnEligible (LayerCurrentSourcePhysical plan selected regimes f)) cell :=
  single_return_source_degree_tag_count (layerCurrentSourceTargetListing cones frees plan selected regimes f)
    (LayerCurrentSourcePhysical plan selected regimes f)
    (layer_current_source_unique_return plan selected regimes f) cell

/-- The refined row tag's added degree is exactly the outgoing
non-return edge count of its actual eligible-edge extension. -/
theorem layer_current_source_degree_actual (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (f : F)
    (chosen : LayerCurrentSourceTargets plan selected regimes f → Prop) :
    (singleReturnSourceDegreeTag (layerCurrentSourceTargetListing cones frees plan selected regimes f)
      (LayerCurrentSourcePhysical plan selected regimes f) chosen).fst.val =
      selectionSize (layerNextTargetListing cones frees selected).elements
        (fun target => LevelPhysicalNode plan.ret target.val ∧
          subsetExtension (LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f) chosen target) := by
  have contained : ∀ target, LevelPhysicalNode plan.ret target.val ∧
      subsetExtension (LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f) chosen target →
        LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f target :=
    fun _ hit => hit.2.1
  have count := contained_selection_size (layerNextTargetListing cones frees selected) contained
  have flags :
      subsetRestriction (LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f)
        (fun target => LevelPhysicalNode plan.ret target.val ∧
          subsetExtension (LayerRegimeFreeAllowed (LayerNextProfiles plan selected) regimes f) chosen target) =
      (fun target => LayerCurrentSourcePhysical plan selected regimes f target ∧ chosen target) := by
    funext target
    apply propext
    constructor
    · rintro ⟨physical, _, edge⟩
      exact ⟨physical, edge⟩
    · rintro ⟨physical, edge⟩
      exact ⟨physical, target.property, edge⟩
  rw [flags] at count
  exact (single_return_row_nonreturn_degree
    (layerCurrentSourceTargetListing cones frees plan selected regimes f)
    (LayerCurrentSourcePhysical plan selected regimes f) chosen).trans count


end ReducibleFlow.Formal

