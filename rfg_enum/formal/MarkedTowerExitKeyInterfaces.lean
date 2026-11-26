module
public import MarkedTowerLevelCoordinates

@[expose] public section

/-! The tower lift's t is the child's NONRETURN outgoing target count.
Its free/mandatory columns are actual child exit vertices classified by
whether they already shoot the parent return. Both keys are derived. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def markedTowerTargetSlots (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (ret : Option (MarkedLevelVertex state)) : FiniteListing (MarkedTowerTargetSlot state q ret) :=
  subtypeListing (markedLevelVertices state) _

noncomputable def markedTowerExitSources (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) : FiniteListing (MarkedTowerExitSource state loopless q) :=
  subtypeListing state.vertices _

theorem marked_tower_target_slot_count (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (ret : Option (MarkedLevelVertex state)) :
    (markedTowerTargetSlots state q ret).elements.length =
      levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q := by
  change (subtypeListing (markedLevelVertices state) (fun r => markedLevelRelation state q r ∧ ret ≠ some r)).elements.length = _
  rw [selection_size_listing]
  unfold levelActualNonReturnDegree
  apply congrArg (selectionSize (markedLevelVertices state).elements)
  funext r
  exact propext and_comm

theorem marked_tower_child_exit_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (a : state.carrier) (member : markedLevelLabel state a = q) :
    (∃ r, (markedTowerLevelData state loopless).outgoing a r) ↔
      ∃ b, ¬ (markedLevelLabel state b = q) ∧ state.relation a b := by
  constructor
  · rintro ⟨r, outgoing⟩
    have actual := (marked_tower_outgoing_physical_edge state loopless a r).mp outgoing
    refine ⟨markedLevelEntry state r, ?_, actual.2⟩
    intro inside
    have same : r = q := (marked_level_entry_spec state r).1.symm.trans inside
    exact actual.1 (member.trans same.symm)
  · rintro ⟨b, outside, edge⟩
    have different : markedLevelLabel state a ≠ markedLevelLabel state b := fun same => outside (same.symm.trans member)
    have target := (marked_level_partition state).commonEntry a b edge different
    refine ⟨markedLevelLabel state b, ?_⟩
    apply (marked_tower_outgoing_physical_edge state loopless a _).mpr
    exact ⟨different, target ▸ edge⟩

theorem marked_tower_return_shot_iff_above_source (state : MarkedStrongState.{u})
    (loopless : Loopless state.relation) (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state)) :
    levelActualReturnShot (markedLevelRelation state) ret q = true ↔
      ∃ a : MarkedTowerExitSource state loopless q, MarkedTowerAboveExit state loopless ret a.val := by
  classical
  change decide (∃ r, ret = some r ∧ markedLevelRelation state q r) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨r, returned, edge⟩
    obtain ⟨a, aq, outgoing⟩ := (markedTowerLevelData state loopless).outgoing_covered q r edge
    exact ⟨⟨a, aq, r, outgoing⟩, r, returned, outgoing⟩
  · rintro ⟨a, r, returned, outgoing⟩
    have edge := (markedTowerLevelData state loopless).outgoing_supported a.val r outgoing
    rw [a.property.1] at edge
    exact ⟨r, returned, edge⟩

/-- Exact a>0 iff g=true compatibility in the tower child key. -/
theorem marked_tower_above_population_shot (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state)) :
    0 < selectionSize (markedTowerExitSources state loopless q).elements
      (fun a => MarkedTowerAboveExit state loopless ret a.val) ↔
        levelActualReturnShot (markedLevelRelation state) ret q = true := by
  rw [marked_tower_return_shot_iff_above_source state loopless q ret]
  have zero := selection_size_zero_iff_absent (markedTowerExitSources state loopless q)
    (fun a => MarkedTowerAboveExit state loopless ret a.val)
  constructor
  · intro positive
    apply Classical.byContradiction
    intro absent
    have empty := zero.mpr (fun a hit => absent ⟨a, hit⟩)
    omega
  · rintro ⟨a, hit⟩
    have nonzero : selectionSize (markedTowerExitSources state loopless q).elements
        (fun a => MarkedTowerAboveExit state loopless ret a.val) ≠ 0 := fun empty => zero.mp empty a hit
    omega

/-- Complete placement cardinality at every physical child degree vector,
using the established transpose and column-degree polynomial directly. -/
theorem marked_tower_exit_placement_degree_count (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (degree : MarkedTowerExitSource state loopless q → Nat) :
    degreePolynomialCoefficient
      (refinedExitLiftPolynomial (markedTowerTargetSlots state q ret) (markedTowerExitSources state loopless q)
        (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)) degree =
      (finiteCardinality ⟨subtypeListing
        (exitLiftEdgesListing (markedTowerTargetSlots state q ret) (markedTowerExitSources state loopless q)
          (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val))
        (fun edges => bipartiteOutDegree (markedTowerTargetSlots state q ret) edges.val = degree)⟩ : Int) :=
  refined_exit_lift_polynomial_degree_count _ _ _ degree

end ReducibleFlow.Formal

