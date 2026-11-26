module
public import LayerRefinedRelativeObservation
public import LayerCurrentDegreeTagSum

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w} {A : Type u}

open Classical

theorem nat_product_nonzero_at_member (entries : List A) (weight : A → Nat)
    (nonzero : (entries.map weight).prod ≠ 0) (a : A) (member : a ∈ entries) :
    weight a ≠ 0 := by
  induction entries with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with equal | inside
    · intro zero
      have headZero : weight head = 0 := equal ▸ zero
      apply nonzero
      simp [headZero]
    · apply ih _ inside
      intro zero
      apply nonzero
      simp [zero]

theorem layer_refined_degree_cell_return_permitted (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) (f : F)
    (cell : LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (nonzero : layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f cell ≠ 0) :
    cell.snd = true → singleReturnEligible
      (LayerCurrentSourcePhysical plan selected.val regimes f) = true := by
  unfold layerCurrentDegreeCellCoefficient layerOutgoingDegreeCoefficient at nonzero
  by_cases permitted : cell.snd = true → singleReturnEligible
      (LayerCurrentSourcePhysical plan selected.val regimes f) = true
  · exact permitted
  · rw [if_neg permitted] at nonzero
    exact False.elim (nonzero rfl)

theorem layer_refined_selected_return_placed (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (r : F) (named : plan.ret = some r)
    (chosen : selected.val (.inr r)) :
    LayerReturnPlaced (layerSelectionSuccessor plan selected) := by
  refine ⟨r, named, ?_⟩
  change 0 < (layerPrefixNextPlan plan selected.val selected.property.1
    selected.property.2.1).position (.inr r)
  rw [layer_prefix_next_selected_position plan selected.val selected.property.1
    selected.property.2.1 (.inr r) chosen]
  omega

/-- A nonzero-weight degree cell cannot shoot a return that was already
placed, or shoot before its placement. These are derived guards. -/
theorem layer_refined_degree_cell_one_shot_next (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime) (f : F)
    (cell : LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (nonzero : layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f cell ≠ 0)
    (count : Nat) (valid : LayerOneShotReturnCount plan count) :
    LayerOneShotReturnCount (layerSelectionSuccessor plan selected)
      (count + bitValue cell.snd) := by
  have permitted := layer_refined_degree_cell_return_permitted cones frees plan selected regimes f cell nonzero
  constructor
  · by_cases placed : LayerReturnPlaced plan
    · obtain ⟨r, named, active⟩ := placed
      have ineligible := layer_current_placed_return_ineligible plan selected.val selected.property.1
        regimes f r named active
      have noShot : cell.snd = false := by
        cases bit : cell.snd with
        | false => rfl
        | true => have contradiction := permitted bit; rw [ineligible] at contradiction; cases contradiction
      rw [noShot]
      exact valid.1
    · rw [valid.2 placed]
      cases cell.snd <;> decide
  · intro notPlaced
    have oldNotPlaced : ¬ LayerReturnPlaced plan := fun oldPlaced =>
      notPlaced (layer_return_placed_successor plan selected oldPlaced)
    have noShot : cell.snd = false := by
      cases bit : cell.snd with
      | false => rfl
      | true =>
        obtain ⟨r, named, chosen, _⟩ :=
          (layer_current_source_return_eligible plan selected.val regimes f).mp (permitted bit)
        exact False.elim (notPlaced (layer_refined_selected_return_placed plan selected r named chosen))
    rw [valid.2 oldNotPlaced, noShot]
    rfl

theorem layer_refined_degree_values_return_invariant (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerReturnCounterInvariant plan old)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (support : ∀ f, layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f) ≠ 0) :
    LayerReturnCounterInvariant (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old cells) := by
  constructor
  · exact layer_one_shot_return_count_next cones frees plan selected
      (fun target => layerRegimeDirectBit (regimes target) = true) old.returnDirect valid.direct
  · intro f
    exact layer_refined_degree_cell_one_shot_next cones frees plan selected regimes f
      (cells f) (support f) (old.returnShots f) (valid.shots f)

theorem layer_refined_degree_product_return_invariant (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (valid : LayerReturnCounterInvariant plan old)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f)
    (support : (frees.elements.map (fun f =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes f (cells f))).prod ≠ 0) :
    LayerReturnCounterInvariant (layerSelectionSuccessor plan selected)
      (layerCurrentDegreeValues cones frees plan selected regimes old cells) :=
  layer_refined_degree_values_return_invariant cones frees plan selected regimes old valid cells
    (fun f => nat_product_nonzero_at_member frees.elements _ support f (frees.complete f))

theorem layer_refined_degree_values_shot_total (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F)
    (cells : ∀ f, LayerCurrentDegreeCell cones frees plan selected.val regimes f) :
    layerTrackedReturnIndegree frees
      (layerCurrentDegreeValues cones frees plan selected regimes old cells) =
      layerTrackedReturnIndegree frees old +
        (frees.elements.map (fun f => bitValue (cells f).snd)).sum :=
  sum_map_add_weights frees.elements old.returnShots (fun f => bitValue (cells f).snd)

theorem layer_refined_return_flag_implies_placed (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (valid : LayerReturnCounterInvariant plan value)
    (f : F) (shot : value.returnShots f ≠ 0) : LayerReturnPlaced plan := by
  by_cases placed : LayerReturnPlaced plan
  · exact placed
  · exact False.elim (shot ((valid.shots f).2 placed))

end ReducibleFlow.Formal

