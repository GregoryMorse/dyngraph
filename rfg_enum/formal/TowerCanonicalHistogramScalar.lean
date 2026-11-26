module
public import TowerHistogramNativeJoin

@[expose] public section

/-! Actual return-child hierarchy extraction supplies the complete histogram
and literal scalar/native fiber count. All witnesses are derived from the
original graph and genuine parent descent, never count/grammar hypotheses. -/
namespace ReducibleFlow.Formal
universe u

theorem tower_actual_child_histogram_scalar (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (parent : HierarchyDescent state.relation (fun _ => True) state.header block.region block.entry.val)
    (loopless : Loopless (block.returnState state).relation)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q) :
    ∃ d : {v // block.region v}, ∃ depth, ∃ frame : TowerPhysicalAncestorFrame state (depth + 1),
      markedLevelEntry (block.returnState state) q = some d ∧
      frame.region depth = block.region ∧ frame.header depth = block.entry.val ∧
      frame.region (depth + 1) = markedTowerReturnPhysicalChild state block q ∧
      frame.header (depth + 1) = d.val ∧
      (finiteCardinality ⟨markedTowerPlacementDataListing (block.returnState state) loopless q
        (some (markedLevelLabel (block.returnState state) none))⟩ : Int) =
        standaloneSelfcoreLift
          (levelActualNonReturnDegree (markedLevelVertices (block.returnState state))
            (markedLevelRelation (block.returnState state))
            (some (markedLevelLabel (block.returnState state) none)) q)
          (((finListing depth).elements.map (fun i => towerAncestorHistogram state depth frame i.castSucc)).sum)
          (towerAncestorHistogram state depth frame ⟨depth, by omega⟩) ∧
      (levelActualReturnShot (markedLevelRelation (block.returnState state))
        (some (markedLevelLabel (block.returnState state) none)) q = true ↔
          0 < ((finListing depth).elements.map (fun i => towerAncestorHistogram state depth frame i.castSucc)).sum) := by
  obtain ⟨d, depth, frame, entry, parentRegion, parentHeader, childRegion, childHeader⟩ :=
    tower_return_child_original_frame state block parent q different fat
  have free := tower_histogram_native_free_join state block loopless q depth frame parentRegion childRegion
  have mandatory := tower_histogram_native_mandatory_join state block loopless q different fat
    depth frame parentRegion childRegion
  have count := standalone_selfcore_lift_whole_tower_fiber (block.returnState state) loopless q
    (some (markedLevelLabel (block.returnState state) none))
  rw [selection_size_listing, selection_size_listing, ← free, ← mandatory] at count
  have shot := marked_tower_above_population_shot (block.returnState state) loopless q
    (some (markedLevelLabel (block.returnState state) none))
  rw [← free] at shot
  exact ⟨d, depth, frame, entry, parentRegion, parentHeader, childRegion, childHeader, count, shot.symm⟩

end ReducibleFlow.Formal

