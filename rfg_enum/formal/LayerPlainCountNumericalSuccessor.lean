module
public import LayerPlainCountState

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Only the four data fields determine a count state; support proofs
cannot distinguish two executable states with the same data. -/
theorem layer_plain_count_state_ext (first second : LayerPlainCountState C)
    (focus : first.focus = second.focus) (depth : first.depth = second.depth)
    (positions : first.conePosition = second.conePosition)
    (populations : first.populations = second.populations) : first = second := by
  cases first
  cases second
  cases focus
  cases depth
  cases positions
  cases populations
  rfl

def layerPlainCountSelectedConePosition (state : LayerPlainCountState C) (chosen : C → Bool) (c : C) : Nat :=
  if chosen c then state.depth + 1 else state.conePosition c

theorem layer_plain_count_selected_cone_old (state : LayerPlainCountState C) (chosen : C → Bool)
    (unplaced : ∀ c, chosen c = true → state.conePosition c = 0) (c : C)
    (active : 0 < state.conePosition c) :
    layerPlainCountSelectedConePosition state chosen c = state.conePosition c := by
  by_cases hit : chosen c = true
  · have zero := unplaced c hit
    omega
  · simp [layerPlainCountSelectedConePosition, hit]

/-- Direct numerical successor: the data use only the cone-selection
bits and the merged-population array. No free-label row allocation is
performed; support hypotheses are proofs and erased from execution. -/
def layerPlainCountNumericalSuccessor (state : LayerPlainCountState C) (chosen : C → Bool)
    (populations : LayerPlainMergedSourceTag → Nat)
    (unplaced : ∀ c, chosen c = true → state.conePosition c = 0)
    (ready : ∀ a c, state.focus a = some c → chosen c = true → 0 < state.conePosition a)
    (cohortSupport : ∀ tag, 0 < populations tag →
      LayerPlainCohortDepthSupport (state.depth + 1) tag.fst.fst)
    (returnBound : numericPopulationMarkedCount layerPlainMergedSourceTagListing populations
      (fun tag => tag.fst.snd) ≤ 1) : LayerPlainCountState C where
  focus := state.focus
  acyclic := state.acyclic
  depth := state.depth + 1
  conePosition := layerPlainCountSelectedConePosition state chosen
  coneBounded := by
    intro c
    by_cases hit : chosen c = true
    · simp [layerPlainCountSelectedConePosition, hit]
    · simp only [layerPlainCountSelectedConePosition, if_neg hit]
      have bound := state.coneBounded c
      omega
  coneEarlier := by
    intro a c edge targetActive
    by_cases hit : chosen c = true
    · have sourceActive := ready a c edge hit
      rw [layer_plain_count_selected_cone_old state chosen unplaced a sourceActive]
      simp only [layerPlainCountSelectedConePosition, if_pos hit]
      have bound := state.coneBounded a
      exact ⟨sourceActive, by omega⟩
    · have targetOld : layerPlainCountSelectedConePosition state chosen c = state.conePosition c := by
        simp [layerPlainCountSelectedConePosition, hit]
      rw [targetOld] at targetActive
      have before := state.coneEarlier a c edge targetActive
      rw [layer_plain_count_selected_cone_old state chosen unplaced a before.1, targetOld]
      exact before
  populations := populations
  cohortSupport := cohortSupport
  returnBound := returnBound

theorem layer_plain_count_numerical_successor_data (state : LayerPlainCountState C) (chosen : C → Bool)
    (populations : LayerPlainMergedSourceTag → Nat)
    (unplaced : ∀ c, chosen c = true → state.conePosition c = 0)
    (ready : ∀ a c, state.focus a = some c → chosen c = true → 0 < state.conePosition a)
    (cohortSupport : ∀ tag, 0 < populations tag →
      LayerPlainCohortDepthSupport (state.depth + 1) tag.fst.fst)
    (returnBound : numericPopulationMarkedCount layerPlainMergedSourceTagListing populations
      (fun tag => tag.fst.snd) ≤ 1) :
    (layerPlainCountNumericalSuccessor state chosen populations unplaced ready cohortSupport returnBound).focus = state.focus ∧
    (layerPlainCountNumericalSuccessor state chosen populations unplaced ready cohortSupport returnBound).depth = state.depth + 1 ∧
    (layerPlainCountNumericalSuccessor state chosen populations unplaced ready cohortSupport returnBound).conePosition =
      layerPlainCountSelectedConePosition state chosen ∧
    (layerPlainCountNumericalSuccessor state chosen populations unplaced ready cohortSupport returnBound).populations = populations :=
  ⟨rfl, rfl, rfl, rfl⟩

end ReducibleFlow.Formal


