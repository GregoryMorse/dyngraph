module
public import NumericPopulationIndexLabels
public import LayerPlainRawMatrixPopulations
public import LayerPlainOutputEvaluation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

def layerPlainMergedSourceTagListing : FiniteListing LayerPlainMergedSourceTag :=
  productListing (productListing layerPlacementCohortListing boolListing) boolListing

theorem layer_plain_merged_source_tag_count : layerPlainMergedSourceTagListing.elements.length = 12 := rfl

def LayerPlainCohortDepthSupport (depth : Nat) (cohort : LayerPlacementCohort) : Prop :=
  match cohort with
  | .unplaced => True
  | .previous => 0 < depth
  | .older => 1 < depth

/-- A global plain count state has numerical free populations, not
free-vertex samples. Cone positions are retained so focus precedence
is not silently lost when older free ranks are collapsed. -/
structure LayerPlainCountState (C : Type u) where
  focus : C → Option C
  acyclic : Acyclic (fun a b => focus a = some b)
  depth : Nat
  conePosition : C → Nat
  coneBounded : ∀ c, conePosition c ≤ depth
  coneEarlier : ∀ a c, focus a = some c → 0 < conePosition c →
    0 < conePosition a ∧ conePosition a < conePosition c
  populations : LayerPlainMergedSourceTag → Nat
  cohortSupport : ∀ tag, 0 < populations tag → LayerPlainCohortDepthSupport depth tag.fst.fst
  returnBound : numericPopulationMarkedCount layerPlainMergedSourceTagListing populations
    (fun tag => tag.fst.snd) ≤ 1

abbrev LayerPlainCountFree (state : LayerPlainCountState C) :=
  Fin (numericPopulationTotal layerPlainMergedSourceTagListing state.populations)

def layerPlainCountFreeListing (state : LayerPlainCountState C) : FiniteListing (LayerPlainCountFree state) :=
  numericPopulationIndexListing layerPlainMergedSourceTagListing state.populations

def layerPlainCountFreeTag (state : LayerPlainCountState C) (f : LayerPlainCountFree state) :
    LayerPlainMergedSourceTag :=
  numericPopulationIndexTag layerPlainMergedSourceTagListing state.populations f

def layerPlainCountFreePosition (state : LayerPlainCountState C) (f : LayerPlainCountFree state) : Nat :=
  match (layerPlainCountFreeTag state f).fst.fst with
  | .unplaced => 0
  | .previous => state.depth
  | .older => 1

def layerPlainCountReturn (state : LayerPlainCountState C) : Option (LayerPlainCountFree state) :=
  numericPopulationMarkedIndex layerPlainMergedSourceTagListing state.populations (fun tag => tag.fst.snd)

theorem layer_plain_count_free_position_bounded (state : LayerPlainCountState C) (f : LayerPlainCountFree state) :
    layerPlainCountFreePosition state f ≤ state.depth := by
  have support := state.cohortSupport (layerPlainCountFreeTag state f)
    (numeric_population_index_tag_positive layerPlainMergedSourceTagListing state.populations f)
  cases cohort : (layerPlainCountFreeTag state f).fst.fst with
  | unplaced => simp [layerPlainCountFreePosition, cohort]
  | previous => simp [layerPlainCountFreePosition, cohort]
  | older =>
    change LayerPlainCohortDepthSupport state.depth (layerPlainCountFreeTag state f).fst.fst at support
    rw [cohort] at support
    change 1 < state.depth at support
    simp only [layerPlainCountFreePosition, cohort]
    omega

/-- Executable canonical plan from counts and the retained cone skeleton. -/
def layerPlainCountPlan (state : LayerPlainCountState C) : LayerPrefixPlan C (LayerPlainCountFree state) where
  focus := state.focus
  acyclic := state.acyclic
  position := fun node => match node with
    | .inl c => state.conePosition c
    | .inr f => layerPlainCountFreePosition state f
  depth := state.depth
  bounded := by
    intro node
    cases node with
    | inl c => exact state.coneBounded c
    | inr f => exact layer_plain_count_free_position_bounded state f
  ret := layerPlainCountReturn state
  focusEarlier := state.coneEarlier

theorem layer_plain_count_free_cohort (state : LayerPlainCountState C) (f : LayerPlainCountFree state) :
    layerPlacementCohort (layerPlainCountPlan state) (.inr f) = (layerPlainCountFreeTag state f).fst.fst := by
  have support := state.cohortSupport (layerPlainCountFreeTag state f)
    (numeric_population_index_tag_positive layerPlainMergedSourceTagListing state.populations f)
  cases cohort : (layerPlainCountFreeTag state f).fst.fst with
  | unplaced => simp [layerPlacementCohort, layerPlainCountPlan, layerPlainCountFreePosition, cohort]
  | previous =>
    rw [cohort] at support
    change 0 < state.depth at support
    have nonzero : state.depth ≠ 0 := by omega
    simp [layerPlacementCohort, layerPlainCountPlan, layerPlainCountFreePosition, cohort, nonzero]
  | older =>
    rw [cohort] at support
    change 1 < state.depth at support
    have different : (1 : Nat) ≠ state.depth := by omega
    simp [layerPlacementCohort, layerPlainCountPlan, layerPlainCountFreePosition, cohort, different]

theorem layer_plain_count_free_return (state : LayerPlainCountState C) (f : LayerPlainCountFree state) :
    (layerPlainCountPlan state).ret = some f ↔ (layerPlainCountFreeTag state f).fst.snd = true :=
  numeric_population_marked_index_iff layerPlainMergedSourceTagListing state.populations
    (fun tag => tag.fst.snd) state.returnBound f

/-- Only degree positivity is stored in a relative plain state.
Output-key counters are restored outside this state by the proved shift. -/
def layerPlainCountValues (state : LayerPlainCountState C) : LayerTrackedValues (LayerPlainCountFree state) where
  direct := 0
  returnDirect := 0
  degree f := bitValue (layerPlainCountFreeTag state f).snd
  returnShots _ := 0

theorem layer_plain_count_free_positive (state : LayerPlainCountState C) (f : LayerPlainCountFree state) :
    layerDegreePositiveBit ((layerPlainCountValues state).degree f) = (layerPlainCountFreeTag state f).snd := by
  change layerDegreePositiveBit (bitValue (layerPlainCountFreeTag state f).snd) = _
  cases (layerPlainCountFreeTag state f).snd <;> rfl

theorem layer_plain_count_free_tag (state : LayerPlainCountState C) (f : LayerPlainCountFree state) :
    layerFreeCohortValueTag (layerPlainCountPlan state)
      (fun v => layerDegreePositiveBit ((layerPlainCountValues state).degree v)) f = layerPlainCountFreeTag state f := by
  classical
  apply Prod.ext
  · apply Prod.ext
    · exact layer_plain_count_free_cohort state f
    · apply Bool.eq_iff_iff.mpr
      simp only [layerFreeCohortValueTag, layerFreeCohortTag, decide_eq_true_eq]
      exact layer_plain_count_free_return state f
  · exact layer_plain_count_free_positive state f

theorem layer_plain_count_state_population (state : LayerPlainCountState C) (tag : LayerPlainMergedSourceTag) :
    (tagFiberListing (layerPlainCountFreeListing state)
      (layerFreeCohortValueTag (layerPlainCountPlan state)
        (fun f => layerDegreePositiveBit ((layerPlainCountValues state).degree f))) tag).elements.length =
      state.populations tag := by
  have same := funext (layer_plain_count_free_tag state)
  rw [same]
  exact numeric_population_index_fiber layerPlainMergedSourceTagListing state.populations tag

end ReducibleFlow.Formal


