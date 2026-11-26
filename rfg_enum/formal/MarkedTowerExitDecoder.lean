module
public import MarkedTowerExitKeyInterfaces

@[expose] public section

/-! Independent current-level exit placements decode into complete
single-entry data. Other cells and parent-return shots are retained;
coverage derives every outgoing support and quotient arc. -/
namespace ReducibleFlow.Formal
universe u

abbrev MarkedTowerPlacement (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state)) :=
  ExitLiftEdges (MarkedTowerTargetSlot state q ret) (MarkedTowerExitSource state loopless q)
    (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val)

noncomputable def markedTowerDecodeOutgoing (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (placement : MarkedTowerPlacement state loopless q ret) (a : state.carrier) (r : MarkedLevelVertex state) : Prop := by
  classical
  exact if markedLevelLabel state a = q ∧ ret ≠ some r then
    ∃ source : MarkedTowerExitSource state loopless q, source.val = a ∧
      ∃ target : MarkedTowerTargetSlot state q ret, target.val = r ∧ placement.val source target
  else (markedTowerLevelData state loopless).outgoing a r

theorem marked_tower_decode_matrix_cell (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (placement : MarkedTowerPlacement state loopless q ret)
    (source : MarkedTowerExitSource state loopless q) (target : MarkedTowerTargetSlot state q ret) :
    markedTowerDecodeOutgoing state loopless q ret placement source.val target.val ↔ placement.val source target := by
  classical
  rw [markedTowerDecodeOutgoing, ite_eq_left ⟨source.property.1, target.property.2⟩]
  constructor
  · rintro ⟨a, sameA, r, sameR, edge⟩
    have aEq : a = source := Subtype.ext sameA
    have rEq : r = target := Subtype.ext sameR
    exact aEq ▸ rEq ▸ edge
  · intro edge; exact ⟨source, rfl, target, rfl, edge⟩

theorem marked_tower_decode_other_cell (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (placement : MarkedTowerPlacement state loopless q ret) (a : state.carrier) (r : MarkedLevelVertex state)
    (other : markedLevelLabel state a ≠ q) :
    markedTowerDecodeOutgoing state loopless q ret placement a r ↔ (markedTowerLevelData state loopless).outgoing a r := by
  classical
  rw [markedTowerDecodeOutgoing, ite_eq_right (fun selected => other selected.1)]

theorem marked_tower_decode_return_shot (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (placement : MarkedTowerPlacement state loopless q ret) (a : state.carrier) (r : MarkedLevelVertex state)
    (returned : ret = some r) :
    markedTowerDecodeOutgoing state loopless q ret placement a r ↔ (markedTowerLevelData state loopless).outgoing a r := by
  classical
  rw [markedTowerDecodeOutgoing, ite_eq_right (fun selected => selected.2 returned)]

noncomputable def markedTowerDecodeData (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (placement : MarkedTowerPlacement state loopless q ret) :
    SingleEntryInflationData (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state) := by
  classical
  let old := markedTowerLevelData state loopless
  refine ⟨old.internal, old.internal_supported, old.internal_loopless, old.internal_strong, old.internal_hu,
    markedTowerDecodeOutgoing state loopless q ret placement, ?_, ?_⟩
  · intro a r edge
    unfold markedTowerDecodeOutgoing at edge
    split at edge
    · rename_i selected
      obtain ⟨source, sameA, target, sameR, _⟩ := edge
      have support := target.property.1
      rw [sameR] at support
      rw [selected.1]
      exact support
    · exact old.outgoing_supported a r edge
  · intro s r edge
    by_cases sourceIsChosen : s = q
    · subst s
      by_cases physical : ret ≠ some r
      · let target : MarkedTowerTargetSlot state q ret := ⟨r, edge, physical⟩
        obtain ⟨source, hit⟩ := placement.property.1 target
        refine ⟨source.val, source.property.1, ?_⟩
        exact (marked_tower_decode_matrix_cell state loopless q ret placement source target).mpr hit
      · obtain ⟨a, aq, outgoing⟩ := old.outgoing_covered q r edge
        refine ⟨a, aq, ?_⟩
        rw [markedTowerDecodeOutgoing, ite_eq_right (fun selected => physical selected.2)]
        exact outgoing
    · obtain ⟨a, aq, outgoing⟩ := old.outgoing_covered s r edge
      refine ⟨a, aq, ?_⟩
      exact (marked_tower_decode_other_cell state loopless q ret placement a r
        (fun same => sourceIsChosen (aq.symm.trans same))).mpr outgoing

theorem marked_tower_decode_exit_eligibility (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (placement : MarkedTowerPlacement state loopless q ret) (a : state.carrier) :
    (∃ r, (markedTowerDecodeData state loopless q ret placement).outgoing a r) ↔
      ∃ r, (markedTowerLevelData state loopless).outgoing a r := by
  classical
  change (∃ r, markedTowerDecodeOutgoing state loopless q ret placement a r) ↔ _
  by_cases chosen : markedLevelLabel state a = q
  · constructor
    · rintro ⟨r, edge⟩
      unfold markedTowerDecodeOutgoing at edge
      split at edge
      · obtain ⟨source, same, _⟩ := edge
        exact same ▸ source.property.2
      · exact ⟨r, edge⟩
    · intro eligible
      let source : MarkedTowerExitSource state loopless q := ⟨a, chosen, eligible⟩
      by_cases above : MarkedTowerAboveExit state loopless ret a
      · obtain ⟨r, returned, outgoing⟩ := above
        exact ⟨r, (marked_tower_decode_return_shot state loopless q ret placement a r returned).mpr outgoing⟩
      · obtain ⟨target, hit⟩ := placement.property.2 source above
        exact ⟨target.val, (marked_tower_decode_matrix_cell state loopless q ret placement source target).mpr hit⟩
  · exact exists_congr (fun r => marked_tower_decode_other_cell state loopless q ret placement a r chosen)

end ReducibleFlow.Formal

