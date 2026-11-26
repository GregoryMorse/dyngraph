module
public import TowerExitScalarCounting

@[expose] public section

/-! Actual standalone valid_header_elections.py _sc_lift body: its full
range(t+1) signed comb/power sum. No graph census or assumed recurrence
is used by the executable function. Natural coordinates are exact cell
populations derived by the tower placement interface. -/
namespace ReducibleFlow.Formal
universe u

def standaloneSelfcoreLift (t a b : Nat) : Int :=
  IntPrefixSum (t + 1) (fun v =>
    AlternatingSign (t - v) * (Binomial t v : Int) * ((2 ^ (v * a) : Nat) : Int) *
      (((2 ^ v - 1) ^ b : Nat) : Int))

theorem standalone_selfcore_lift_count (t a b : Nat) :
    standaloneSelfcoreLift t a b = (CoverageLiftNumber t a b : Int) := (coverage_lift_formula t a b).symm

theorem standalone_selfcore_lift_nonnegative (t a b : Nat) : 0 ≤ standaloneSelfcoreLift t a b := by
  rw [standalone_selfcore_lift_count]
  exact Int.natCast_nonneg _

/-- Every original independent physical placement in the complete fixed
fiber is counted by the ACTUAL standalone scalar body at its literal
NONRETURN outgoing target and above/settled child populations. -/
theorem standalone_selfcore_lift_whole_tower_fiber (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state)) :
    (finiteCardinality ⟨markedTowerPlacementDataListing state loopless q ret⟩ : Int) =
      standaloneSelfcoreLift
        (levelActualNonReturnDegree (markedLevelVertices state) (markedLevelRelation state) ret q)
        (subtypeListing (markedTowerExitSources state loopless q)
          (fun a => MarkedTowerAboveExit state loopless ret a.val)).elements.length
        (subtypeListing (markedTowerExitSources state loopless q)
          (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)).elements.length := by
  have count := marked_tower_whole_fiber_scalar_lift state loopless q ret
  rw [marked_tower_target_slot_count] at count
  exact count

end ReducibleFlow.Formal

