module
public import MarkedTowerReturnFreePopulation

@[expose] public section

/-! Actual canonical mandatory columns and the whole scalar placement count
in original physical coordinates. FULL degrees and collapsed target counts
retain their existing definitions. -/
namespace ReducibleFlow.Formal
universe u
open Classical

def markedTowerReturnPhysicalChild (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (q : MarkedLevelVertex (block.returnState state)) (b : state.carrier) : Prop :=
  ∃ z : {v // block.region v}, b = z.val ∧ markedLevelLabel (block.returnState state) (some z) = q

theorem marked_tower_return_exit_original (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (noFresh : markedLevelLabel (block.returnState state) none ≠ q)
    (a : {v // block.region v}) (member : markedLevelLabel (block.returnState state) (some a) = q) :
    (∃ r, (markedTowerLevelData (block.returnState state) loopless).outgoing (some a) r) ↔
      ∃ b, ¬ markedTowerReturnPhysicalChild state block q b ∧ state.relation a.val b := by
  rw [marked_tower_child_exit_iff (block.returnState state) loopless q (some a) member]
  constructor
  · rintro ⟨target, outside, edge⟩
    cases target with
    | none =>
      obtain ⟨b, above, edge⟩ := edge
      refine ⟨b, ?_, edge⟩
      rintro ⟨z, same, _⟩
      exact above (same ▸ z.property)
    | some b =>
      refine ⟨b.val, ?_, edge⟩
      rintro ⟨z, same, label⟩
      have equal : b = z := Subtype.ext same
      exact outside (equal.symm ▸ label)
  · rintro ⟨b, outside, edge⟩
    by_cases parent : block.region b
    · exact ⟨some ⟨b, parent⟩, fun label => outside ⟨⟨b, parent⟩, rfl, label⟩, edge⟩
    · exact ⟨none, noFresh, b, parent, edge⟩

theorem marked_tower_return_mandatory_population_original (state : MarkedStrongState.{u})
    (block : MarkedPeelBlock state) (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q) :
    selectionSize (markedTowerExitSources (block.returnState state) loopless q).elements
      (fun a => ¬ MarkedTowerAboveExit (block.returnState state) loopless
        (some (markedLevelLabel (block.returnState state) none)) a.val) =
    selectionSize (subtypeListing state.vertices block.region).elements
      (fun a => markedLevelLabel (block.returnState state) (some a) = q ∧
        (∃ b, ¬ markedTowerReturnPhysicalChild state block q b ∧ state.relation a.val b) ∧
        ¬ (∃ b, ¬ block.region b ∧ state.relation a.val b)) := by
  let child := block.returnState state
  let ret := some (markedLevelLabel child none)
  let source := fun v => markedLevelLabel child v = q ∧ ∃ r, (markedTowerLevelData child loopless).outgoing v r
  let P := fun v => source v ∧ ¬ MarkedTowerAboveExit child loopless ret v
  have support : ∀ v, P v → source v := fun _ selected => selected.1
  have contained := contained_selection_size child.vertices support
  have flags : subsetRestriction source P =
      fun a : MarkedTowerExitSource child loopless q => ¬ MarkedTowerAboveExit child loopless ret a.val := by
    funext a
    exact propext ⟨fun selected => selected.2, fun mandatory => ⟨a.property, mandatory⟩⟩
  rw [flags] at contained
  obtain ⟨_, _, _, fibers⟩ := marked_return_level_fat_child_old_scc state block q different fat
  have noFresh : markedLevelLabel child none ≠ q := by
    intro member
    obtain ⟨z, impossible, _⟩ := (fibers none).mp member
    cases impossible
  have absent : ¬ P none := fun selected => noFresh selected.1.1
  have split := selection_size_option_split (subtypeListing state.vertices block.region) P
  rw [ite_eq_right absent, Nat.zero_add] at split
  refine contained.trans (split.trans ?_)
  apply congrArg (selectionSize (subtypeListing state.vertices block.region).elements)
  funext a
  apply propext
  constructor
  · rintro ⟨⟨member, outgoing⟩, mandatory⟩
    exact ⟨member, (marked_tower_return_exit_original state block loopless q noFresh a member).mp outgoing,
      fun above => mandatory ((marked_tower_return_above_original state block loopless a).mpr above)⟩
  · rintro ⟨member, outgoing, mandatory⟩
    exact ⟨⟨member, (marked_tower_return_exit_original state block loopless q noFresh a member).mpr outgoing⟩,
      fun above => mandatory ((marked_tower_return_above_original state block loopless a).mp above)⟩

theorem standalone_selfcore_lift_return_physical_populations (state : MarkedStrongState.{u})
    (block : MarkedPeelBlock state) (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q) :
    (finiteCardinality ⟨markedTowerPlacementDataListing (block.returnState state) loopless q
      (some (markedLevelLabel (block.returnState state) none))⟩ : Int) =
    standaloneSelfcoreLift
      (levelActualNonReturnDegree (markedLevelVertices (block.returnState state))
        (markedLevelRelation (block.returnState state)) (some (markedLevelLabel (block.returnState state) none)) q)
      (selectionSize (subtypeListing state.vertices block.region).elements
        (fun a => markedLevelLabel (block.returnState state) (some a) = q ∧
          ∃ b, ¬ block.region b ∧ state.relation a.val b))
      (selectionSize (subtypeListing state.vertices block.region).elements
        (fun a => markedLevelLabel (block.returnState state) (some a) = q ∧
          (∃ b, ¬ markedTowerReturnPhysicalChild state block q b ∧ state.relation a.val b) ∧
          ¬ (∃ b, ¬ block.region b ∧ state.relation a.val b))) := by
  have count := standalone_selfcore_lift_whole_tower_fiber (block.returnState state) loopless q
    (some (markedLevelLabel (block.returnState state) none))
  rw [selection_size_listing, selection_size_listing,
    marked_tower_return_free_population_original state block loopless q,
    marked_tower_return_mandatory_population_original state block loopless q different fat] at count
  exact count

end ReducibleFlow.Formal

