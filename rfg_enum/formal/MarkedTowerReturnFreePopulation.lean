module
public import MarkedTowerReturnColumnRecovery
public import MarkedDAGOptionStatistics
public import ContainedSubsets

@[expose] public section

/-! The native free-column population is the whole original physical child
population shooting outside its parent. No fresh or non-exiting column is counted. -/
namespace ReducibleFlow.Formal
universe u
open Classical

theorem marked_tower_return_free_population_original (state : MarkedStrongState.{u})
    (block : MarkedPeelBlock state) (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state)) :
    selectionSize (markedTowerExitSources (block.returnState state) loopless q).elements
      (fun a => MarkedTowerAboveExit (block.returnState state) loopless
        (some (markedLevelLabel (block.returnState state) none)) a.val) =
    selectionSize (subtypeListing state.vertices block.region).elements
      (fun a => markedLevelLabel (block.returnState state) (some a) = q ∧
        ∃ b, ¬ block.region b ∧ state.relation a.val b) := by
  let child := block.returnState state
  let ret := some (markedLevelLabel child none)
  let P := fun v => markedLevelLabel child v = q ∧ MarkedTowerAboveExit child loopless ret v
  have support : ∀ v, P v → markedLevelLabel child v = q ∧
      ∃ r, (markedTowerLevelData child loopless).outgoing v r := by
    rintro v ⟨member, r, _, edge⟩
    exact ⟨member, r, edge⟩
  have contained := contained_selection_size child.vertices support
  have flags : subsetRestriction _ P =
      fun a : MarkedTowerExitSource child loopless q => MarkedTowerAboveExit child loopless ret a.val := by
    funext a
    exact propext ⟨fun selected => selected.2, fun above => ⟨a.property.1, above⟩⟩
  rw [flags] at contained
  have noFresh : ¬ P none := by
    rintro ⟨_, r, returned, edge⟩
    have same := Option.some.inj returned
    have actual := (marked_tower_outgoing_physical_edge child loopless none r).mp edge
    exact actual.1 same
  have split := selection_size_option_split (subtypeListing state.vertices block.region) P
  rw [ite_eq_right noFresh, Nat.zero_add] at split
  refine contained.trans (split.trans ?_)
  apply congrArg (selectionSize (subtypeListing state.vertices block.region).elements)
  funext a
  exact propext (and_congr_right (fun _ => marked_tower_return_above_original state block loopless a))

theorem marked_tower_return_g_population_original (state : MarkedStrongState.{u})
    (block : MarkedPeelBlock state) (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state)) :
    levelActualReturnShot (markedLevelRelation (block.returnState state))
      (some (markedLevelLabel (block.returnState state) none)) q = true ↔
      0 < selectionSize (subtypeListing state.vertices block.region).elements
        (fun a => markedLevelLabel (block.returnState state) (some a) = q ∧
          ∃ b, ¬ block.region b ∧ state.relation a.val b) := by
  rw [← marked_tower_return_free_population_original state block loopless q]
  exact (marked_tower_above_population_shot (block.returnState state) loopless q _).symm

end ReducibleFlow.Formal

