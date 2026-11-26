module
public import LayerPrefixNextPlan
public import FiniteLabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {C : Type u} {F : Type w} {G : Type z}

open Classical

inductive LayerPlacementCohort where
  | unplaced
  | previous
  | older
  deriving DecidableEq

noncomputable def layerPlacementCohort (plan : LayerPrefixPlan C F) (node : Sum C F) :
    LayerPlacementCohort :=
  if plan.position node = 0 then .unplaced
  else if plan.position node = plan.depth then .previous else .older

theorem layer_placement_cohort_unplaced (plan : LayerPrefixPlan C F) (node : Sum C F) :
    layerPlacementCohort plan node = .unplaced ↔ plan.position node = 0 := by
  by_cases zero : plan.position node = 0
  · simp [layerPlacementCohort, zero]
  · by_cases previous : plan.position node = plan.depth <;> simp [layerPlacementCohort, zero, previous]

theorem layer_placement_cohort_previous (plan : LayerPrefixPlan C F) (node : Sum C F) :
    layerPlacementCohort plan node = .previous ↔ 0 < plan.position node ∧ plan.position node = plan.depth := by
  by_cases zero : plan.position node = 0
  · simp [layerPlacementCohort, zero]
  · by_cases previous : plan.position node = plan.depth
    · simp [layerPlacementCohort, previous]
      omega
    · simp [layerPlacementCohort, zero, previous]

theorem layer_placement_cohort_active (plan : LayerPrefixPlan C F) (node : Sum C F) :
    layerPlacementCohort plan node ≠ .unplaced ↔ 0 < plan.position node := by
  rw [ne_eq, layer_placement_cohort_unplaced]
  omega

/-- The next cohort is read from the real successor placement: every
selected vertex is previous, every surviving old vertex becomes older,
and the remaining vertices stay unplaced. -/
theorem layer_placement_cohort_next (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (unplaced : ∀ v, selected v → plan.position v = 0) (ready : LayerNextFocusReady plan selected)
    (node : Sum C F) :
    layerPlacementCohort (layerPrefixNextPlan plan selected unplaced ready) node =
      if selected node then .previous
      else if layerPlacementCohort plan node = .unplaced then .unplaced else .older := by
  by_cases chosen : selected node
  · have rank := layer_prefix_next_selected_position plan selected unplaced ready node chosen
    change (if (layerPrefixNextPlan plan selected unplaced ready).position node = 0 then _
      else if (layerPrefixNextPlan plan selected unplaced ready).position node =
        (layerPrefixNextPlan plan selected unplaced ready).depth then _ else _) = _
    rw [rank]
    simp [layerPrefixNextPlan, chosen]
  · have rank : (layerPrefixNextPlan plan selected unplaced ready).position node = plan.position node := by
      change layerPlacementNextPosition plan.position plan.depth selected node = plan.position node
      simp [layerPlacementNextPosition, chosen]
    have notNext : plan.position node ≠ plan.depth + 1 := by
      have bound := plan.bounded node
      omega
    change (if (layerPrefixNextPlan plan selected unplaced ready).position node = 0 then _
      else if (layerPrefixNextPlan plan selected unplaced ready).position node =
        (layerPrefixNextPlan plan selected unplaced ready).depth then _ else _) = _
    rw [rank]
    simp only [layerPrefixNextPlan, if_neg chosen, notNext, ↓reduceIte]
    by_cases zero : plan.position node = 0
    · simp [zero, (layer_placement_cohort_unplaced plan node).mpr zero]
    · have notUnplaced : layerPlacementCohort plan node ≠ .unplaced :=
        fun hit => zero ((layer_placement_cohort_unplaced plan node).mp hit)
      simp [zero, notUnplaced]

def layerFreeNodeLabels (labels : LabelIso F G) : LabelIso (Sum C F) (Sum C G) where
  forward := Sum.map id labels.forward
  backward := Sum.map id labels.backward
  left_inverse := by
    intro node
    cases node <;> simp [Sum.map, labels.left_inverse]
  right_inverse := by
    intro node
    cases node <;> simp [Sum.map, labels.right_inverse]

/-- State correspondence keeps the literal cone focus and the cohort
of every cone/free. It deliberately forgets older absolute ranks. -/
structure LayerCohortStateMatch (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G) : Prop where
  focus : ∀ c, second.focus c = first.focus c
  cohorts : ∀ node, layerPlacementCohort second ((layerFreeNodeLabels labels).forward node) =
    layerPlacementCohort first node
  returnNode : ∀ f, second.ret = some (labels.forward f) ↔ first.ret = some f
  firstLayer : second.depth = 0 ↔ first.depth = 0

theorem layer_cohort_state_active (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (node : Sum C F) :
    0 < second.position ((layerFreeNodeLabels labels).forward node) ↔ 0 < first.position node := by
  rw [← layer_placement_cohort_active, same.cohorts, layer_placement_cohort_active]

theorem layer_cohort_state_previous (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (node : Sum C F) :
    (0 < second.position ((layerFreeNodeLabels labels).forward node) ∧
      second.position ((layerFreeNodeLabels labels).forward node) = second.depth) ↔
    (0 < first.position node ∧ first.position node = first.depth) := by
  rw [← layer_placement_cohort_previous, same.cohorts, layer_placement_cohort_previous]

theorem layer_cohort_state_unplaced (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (node : Sum C F) :
    second.position ((layerFreeNodeLabels labels).forward node) = 0 ↔ first.position node = 0 := by
  rw [← layer_placement_cohort_unplaced, same.cohorts, layer_placement_cohort_unplaced]

theorem layer_cohort_state_next (labels : LabelIso F G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : Sum C F → Prop) (secondSelected : Sum C G → Prop)
    (marks : ∀ node, secondSelected ((layerFreeNodeLabels labels).forward node) ↔ firstSelected node)
    (firstUnplaced : ∀ v, firstSelected v → first.position v = 0)
    (secondUnplaced : ∀ v, secondSelected v → second.position v = 0)
    (firstReady : LayerNextFocusReady first firstSelected)
    (secondReady : LayerNextFocusReady second secondSelected) :
    LayerCohortStateMatch labels (layerPrefixNextPlan first firstSelected firstUnplaced firstReady)
      (layerPrefixNextPlan second secondSelected secondUnplaced secondReady) where
  focus := same.focus
  cohorts := by
    intro node
    rw [layer_placement_cohort_next, layer_placement_cohort_next, same.cohorts]
    have selectedEq := propext (marks node)
    rw [selectedEq]
  returnNode := same.returnNode
  firstLayer := by
    change second.depth + 1 = 0 ↔ first.depth + 1 = 0
    omega

end ReducibleFlow.Formal

