module
public import MarkedTowerExitDecoder

@[expose] public section

/-! BOTH inverse maps for the WHOLE independent current-level placement
fiber. Its constraints fix internal cells, other sources, ancestor shots
and the exact child return-in set; they never assume a decoded matrix. -/
namespace ReducibleFlow.Formal
universe u

def MarkedTowerPlacementData (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state)) :=
  {data : SingleEntryInflationData (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state) //
    data.internal = (markedTowerLevelData state loopless).internal ∧
      (∀ a r, markedLevelLabel state a ≠ q → (data.outgoing a r ↔ (markedTowerLevelData state loopless).outgoing a r)) ∧
      (∀ a r, ret = some r → (data.outgoing a r ↔ (markedTowerLevelData state loopless).outgoing a r)) ∧
      ∀ a, (∃ r, data.outgoing a r) ↔ ∃ r, (markedTowerLevelData state loopless).outgoing a r}

noncomputable def markedTowerPlacementToData (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (placement : MarkedTowerPlacement state loopless q ret) : MarkedTowerPlacementData state loopless q ret :=
  ⟨markedTowerDecodeData state loopless q ret placement, rfl,
    marked_tower_decode_other_cell state loopless q ret placement,
    marked_tower_decode_return_shot state loopless q ret placement,
    marked_tower_decode_exit_eligibility state loopless q ret placement⟩

noncomputable def markedTowerDataToPlacement (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) : MarkedTowerPlacement state loopless q ret := by
  classical
  refine ⟨fun source target => data.val.outgoing source.val target.val, ?_, ?_⟩
  · intro target
    obtain ⟨a, aq, edge⟩ := data.val.outgoing_covered q target.val target.property.1
    have eligible := (data.property.2.2.2 a).mp ⟨target.val, edge⟩
    exact ⟨⟨a, aq, eligible⟩, edge⟩
  · intro source mandatory
    obtain ⟨r, edge⟩ := (data.property.2.2.2 source.val).mpr source.property.2
    have physical : ret ≠ some r := fun returned => mandatory
      ⟨r, returned, (data.property.2.2.1 source.val r returned).mp edge⟩
    have target := data.val.outgoing_supported source.val r edge
    rw [source.property.1] at target
    exact ⟨⟨r, target, physical⟩, edge⟩

theorem marked_tower_placement_roundtrip (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (placement : MarkedTowerPlacement state loopless q ret) :
    markedTowerDataToPlacement state loopless q ret (markedTowerPlacementToData state loopless q ret placement) = placement := by
  apply Subtype.ext
  funext source target
  apply propext
  exact marked_tower_decode_matrix_cell state loopless q ret placement source target

theorem marked_tower_placement_data_roundtrip (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) :
    markedTowerPlacementToData state loopless q ret (markedTowerDataToPlacement state loopless q ret data) = data := by
  classical
  apply Subtype.ext
  apply single_entry_inflation_data_ext
  · exact data.property.1.symm
  · funext a r
    change markedTowerDecodeOutgoing state loopless q ret (markedTowerDataToPlacement state loopless q ret data) a r = data.val.outgoing a r
    apply propext
    by_cases selected : markedLevelLabel state a = q ∧ ret ≠ some r
    · rw [markedTowerDecodeOutgoing, ite_eq_left selected]
      constructor
      · rintro ⟨source, sameA, target, sameR, edge⟩
        change data.val.outgoing source.val target.val at edge
        exact sameA ▸ sameR ▸ edge
      · intro edge
        have eligible := (data.property.2.2.2 a).mp ⟨r, edge⟩
        have target := data.val.outgoing_supported a r edge
        rw [selected.1] at target
        exact ⟨⟨a, selected.1, eligible⟩, rfl, ⟨r, target, selected.2⟩, rfl, edge⟩
    · rw [markedTowerDecodeOutgoing, ite_eq_right selected]
      by_cases other : markedLevelLabel state a ≠ q
      · exact (data.property.2.1 a r other).symm
      · have chosen : markedLevelLabel state a = q := Classical.byContradiction other
        have returned : ret = some r := Classical.byContradiction (fun absent => selected ⟨chosen, absent⟩)
        exact (data.property.2.2.1 a r returned).symm

noncomputable def markedTowerPlacementDataLabels (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state)) :
    LabelIso (MarkedTowerPlacement state loopless q ret) (MarkedTowerPlacementData state loopless q ret) where
  forward := markedTowerPlacementToData state loopless q ret
  backward := markedTowerDataToPlacement state loopless q ret
  left_inverse := marked_tower_placement_roundtrip state loopless q ret
  right_inverse := marked_tower_placement_data_roundtrip state loopless q ret

noncomputable def markedTowerPlacementDataListing (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state)) :
    FiniteListing (MarkedTowerPlacementData state loopless q ret) := by
  let placements := exitLiftEdgesListing (markedTowerTargetSlots state q ret)
    (markedTowerExitSources state loopless q) (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)
  exact listingFromCover (placements.elements.map (markedTowerPlacementToData state loopless q ret))
    (fun data => List.mem_map.mpr ⟨markedTowerDataToPlacement state loopless q ret data,
      placements.complete _, marked_tower_placement_data_roundtrip state loopless q ret data⟩)

theorem marked_tower_whole_placement_fiber_count (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state)) :
    finiteCardinality ⟨markedTowerPlacementDataListing state loopless q ret⟩ =
      finiteCardinality ⟨exitLiftEdgesListing (markedTowerTargetSlots state q ret)
        (markedTowerExitSources state loopless q) (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)⟩ := by
  let labels := markedTowerPlacementDataLabels state loopless q ret
  exact cardinality_bijection _ _ labels.backward labels.forward labels.right_inverse labels.left_inverse

end ReducibleFlow.Formal

