module
public import LayerPlainCountPopulationGuards
public import LayerPlainSupportedNumericalSuccessor

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- Every noninitial state reached by a nonempty layer has a newest node.
This is derived below for actual and numerical successors. -/
def LayerPlainCountOccupied (state : LayerPlainCountState C) : Prop :=
  state.depth = 0 ∨ (∃ c, layerPlainCountConeCohort state c = .previous) ∨
    (∃ tag, tag.fst.fst = .previous ∧ 0 < state.populations tag)

def LayerPlainProductionFirst (state : LayerPlainCountState C) : Prop :=
  (∀ c, layerPlainCountConeCohort state c = .unplaced) ∧
    layerPlainPhysicalCohortCount state .previous = 0 ∧
      layerPlainPhysicalCohortCount state .older = 0 ∧ layerPlainReturnStatus state ≠ 2

def LayerPlainProductionTerminal (state : LayerPlainCountState C) : Prop :=
  (∀ c, layerPlainCountConeCohort state c ≠ .unplaced) ∧
    layerPlainPhysicalCohortCount state .unplaced = 0 ∧ layerPlainReturnStatus state ≠ 1

theorem layer_plain_count_initial_placed_population_zero (state : LayerPlainCountState C)
    (initial : state.depth = 0) (tag : LayerPlainMergedSourceTag)
    (placed : tag.fst.fst ≠ .unplaced) : state.populations tag = 0 := by
  by_cases zero : state.populations tag = 0
  · exact zero
  · have positive : 0 < state.populations tag := by omega
    have support := state.cohortSupport tag positive
    rw [initial] at support
    cases cohort : tag.fst.fst with
    | unplaced => exact False.elim (placed cohort)
    | previous => rw [cohort] at support; change 0 < 0 at support; omega
    | older => rw [cohort] at support; change 1 < 0 at support; omega

theorem layer_plain_actual_nonempty_successor_occupied (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (value : LayerTrackedValues F) :
    LayerPlainCountOccupied (layerPlainCountStateOfPlan frees (layerSelectionSuccessor plan selected) value) := by
  classical
  obtain ⟨node, hit⟩ := selected.property.2.2
  have position := layer_prefix_next_selected_position plan selected.val selected.property.1
    selected.property.2.1 node hit
  have cohort : layerPlacementCohort (layerSelectionSuccessor plan selected) node = .previous := by
    apply (layer_placement_cohort_previous _ _).mpr
    constructor
    · change 0 < (layerPrefixNextPlan plan selected.val selected.property.1 selected.property.2.1).position node
      rw [position]
      omega
    · exact position
  cases node with
  | inl c => exact Or.inr (Or.inl ⟨c, cohort⟩)
  | inr f =>
    let tag := layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
      (fun v => layerDegreePositiveBit (value.degree v)) f
    have positive := finite_listing_positive
      (tagFiberListing frees
        (layerFreeCohortValueTag (layerSelectionSuccessor plan selected)
          (fun v => layerDegreePositiveBit (value.degree v))) tag) ⟨f, rfl⟩
    exact Or.inr (Or.inr ⟨tag, cohort, positive⟩)

theorem layer_plain_raw_successor_occupied [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected.val old) :
    LayerPlainCountOccupied (layerPlainRawCountSuccessor frees plan selected old summary matrix) :=
  layer_plain_actual_nonempty_successor_occupied frees plan selected
    (layerPlainSummaryValues summary old (layerPlainRawCanonicalCells frees plan selected.val old matrix))

theorem layer_plain_supported_numerical_successor_occupied [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix frees plan selected.val old)
    (supported : layerPlainRawMatrixWeight frees plan selected.val old summary matrix ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    LayerPlainCountOccupied
      (layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix supported chosen selectionMatch) := by
  rw [layer_plain_supported_numerical_successor_eq frees plan selected old summary matrix supported chosen selectionMatch]
  exact layer_plain_raw_successor_occupied frees plan selected old summary matrix

theorem layer_plain_normalized_occupied [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (occupied : LayerPlainCountOccupied state) :
    LayerPlainCountOccupied (layerPlainConeNormalizedState cones state) := by
  rcases occupied with initial | ⟨c, previous⟩ | ⟨tag, previous, positive⟩
  · exact Or.inl ((layer_plain_normalized_depth_initial cones state).mpr initial)
  · apply Or.inr
    apply Or.inl
    refine ⟨c, ?_⟩
    have same := layer_plain_normalized_cone_cohort cones state c
    exact same.trans previous
  · exact Or.inr (Or.inr ⟨tag, previous, positive⟩)

/-- The Python initial-phase predicate is equivalent to zero depth on
every state produced by nonempty layer transitions. No past history or
explicit phase bit is needed in this predicate. -/
theorem layer_plain_production_first_iff (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state) :
    LayerPlainProductionFirst state ↔ state.depth = 0 := by
  constructor
  · rintro ⟨cones, previousEmpty, olderEmpty, returnNotPlaced⟩
    rcases occupied with initial | ⟨c, previous⟩ | ⟨tag, previous, positive⟩
    · exact initial
    · have impossible := (cones c).symm.trans previous
      cases impossible
    · rcases tag with ⟨⟨cohort, marked⟩, bit⟩
      change cohort = .previous at previous
      subst cohort
      cases marked with
      | false =>
        change state.populations ((.previous, false), false) +
          state.populations ((.previous, false), true) = 0 at previousEmpty
        cases bit <;> omega
      | true =>
        have zero := ((layer_plain_guard_no_placed_return state guard).mp returnNotPlaced).1
        have bitZero := guard ((.previous, true), bit) positive (Or.inr (Or.inl rfl))
        change bit = false at bitZero
        subst bit
        change state.populations ((.previous, true), false) = 0 at zero
        omega
  · intro initial
    refine ⟨layer_plain_count_initial_cone state initial, ?_, ?_, ?_⟩
    · unfold layerPlainPhysicalCohortCount layerPlainPhysicalPopulation
      rw [layer_plain_count_initial_placed_population_zero state initial ((.previous, false), false) (by decide),
        layer_plain_count_initial_placed_population_zero state initial ((.previous, false), true) (by decide)]
    · unfold layerPlainPhysicalCohortCount layerPlainPhysicalPopulation
      rw [layer_plain_count_initial_placed_population_zero state initial ((.older, false), false) (by decide),
        layer_plain_count_initial_placed_population_zero state initial ((.older, false), true) (by decide)]
    · apply (layer_plain_guard_no_placed_return state guard).mpr
      exact ⟨layer_plain_count_initial_placed_population_zero state initial ((.previous, true), false) (by decide),
        layer_plain_count_initial_placed_population_zero state initial ((.older, true), false) (by decide)⟩

theorem layer_plain_guard_unplaced_population_terminal_zero (state : LayerPlainCountState C)
    (allPlaced : ∀ node, 0 < (layerPlainCountPlan state).position node)
    (marked bit : Bool) : state.populations ((.unplaced, marked), bit) = 0 := by
  by_cases zero : state.populations ((.unplaced, marked), bit) = 0
  · exact zero
  · have positive : 0 < state.populations ((.unplaced, marked), bit) := by omega
    have fiberPositive : 0 < (tagFiberListing (layerPlainCountFreeListing state)
        (layerPlainCountFreeTag state) ((.unplaced, marked), bit)).elements.length := by
      change 0 < (tagFiberListing (numericPopulationIndexListing layerPlainMergedSourceTagListing state.populations)
        (numericPopulationIndexTag layerPlainMergedSourceTagListing state.populations) ((.unplaced, marked), bit)).elements.length
      rw [numeric_population_index_fiber]
      exact positive
    obtain ⟨f, same⟩ := finite_tag_positive_fiber_witness
      (layerPlainCountFreeListing state) (layerPlainCountFreeTag state) ((.unplaced, marked), bit) fiberPositive
    have cohort := congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.fst) same
    rw [← layer_plain_count_free_cohort state f] at cohort
    have position := (layer_placement_cohort_unplaced _ _).mp cohort
    have placed := allPlaced (.inr f)
    omega

/-- The program's terminal guard is exactly completion of all cone,
physical-free and optional-return placements, not just cone completion. -/
theorem layer_plain_production_terminal_iff (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations) :
    LayerPlainProductionTerminal state ↔
      ∀ node, 0 < (layerPlainCountPlan state).position node := by
  constructor
  · rintro ⟨cones, physicalEmpty, returnNotPending⟩ node
    cases node with
    | inl c =>
      exact (layer_placement_cohort_active (layerPlainCountPlan state) (.inl c)).mp (cones c)
    | inr f =>
      apply (layer_placement_cohort_active _ _).mp
      intro unplaced
      rw [layer_plain_count_free_cohort state f] at unplaced
      have positive := numeric_population_index_tag_positive layerPlainMergedSourceTagListing state.populations f
      change 0 < state.populations (layerPlainCountFreeTag state f) at positive
      rcases tag : layerPlainCountFreeTag state f with ⟨⟨cohort, marked⟩, bit⟩
      rw [tag] at unplaced positive
      change cohort = .unplaced at unplaced
      subst cohort
      cases marked with
      | false =>
        change state.populations ((.unplaced, false), false) +
          state.populations ((.unplaced, false), true) = 0 at physicalEmpty
        cases bit <;> omega
      | true =>
        have bitZero := guard ((.unplaced, true), bit) positive (Or.inl rfl)
        change bit = false at bitZero
        subst bit
        have pending : 0 < layerPlainVirtualCohortCount state .unplaced := positive
        exact returnNotPending ((layer_plain_guard_pending_return_status state guard).mpr pending)
  · intro allPlaced
    refine ⟨?_, ?_, ?_⟩
    · intro c
      exact (layer_placement_cohort_active _ _).mpr (allPlaced (.inl c))
    · unfold layerPlainPhysicalCohortCount layerPlainPhysicalPopulation
      rw [layer_plain_guard_unplaced_population_terminal_zero state allPlaced false false,
        layer_plain_guard_unplaced_population_terminal_zero state allPlaced false true]
    · change ¬ layerPlainReturnStatus state = 1
      rw [layer_plain_guard_pending_return_status state guard]
      have zero := layer_plain_guard_unplaced_population_terminal_zero state allPlaced true false
      change ¬ 0 < state.populations ((.unplaced, true), false)
      omega

/-- The canonical numerical transition closes both reachable-state
guards from the parent's population guard. Neither guard is an
assumption about the child or a stored execution history. -/
theorem layer_plain_canonical_supported_successor_guards (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations)
    (selected : LayerNextSelection (layerPlainCountPlan state)) (summary : LayerPlainRegimeSummary)
    (matrix : LayerPlainRawMatrix (layerPlainCountFreeListing state) (layerPlainCountPlan state)
      selected.val (layerPlainCountValues state))
    (supported : layerPlainRawMatrixWeight (layerPlainCountFreeListing state) (layerPlainCountPlan state)
      selected.val (layerPlainCountValues state) summary matrix ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    let child := layerPlainSupportedNumericalSuccessor (layerPlainCountFreeListing state)
      (layerPlainCountPlan state) selected (layerPlainCountValues state) summary matrix supported chosen selectionMatch
    LayerNumericPlainPopulationGuard child.populations ∧ LayerPlainCountOccupied child :=
  ⟨layer_plain_supported_numerical_population_guard (layerPlainCountFreeListing state) (layerPlainCountPlan state)
      selected (layerPlainCountValues state) (layer_plain_count_guard_idle_invariant state guard)
      summary matrix supported chosen selectionMatch,
    layer_plain_supported_numerical_successor_occupied (layerPlainCountFreeListing state) (layerPlainCountPlan state)
      selected (layerPlainCountValues state) summary matrix supported chosen selectionMatch⟩

end ReducibleFlow.Formal

