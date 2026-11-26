module
public import MarkedTowerExitPlacementBijection

@[expose] public section

/-! Reassembly preserves complete return relations of ALL cells, not
merely aggregate exit counts. Child marked-validity can therefore be
reused in both directions. Strongness and quotient recovery are derived. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def markedTowerPlacementRelation (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) := singleEntryInflationRelation data.val

theorem marked_tower_data_exterior_exit_iff (state : MarkedStrongState.{u})
    (data : SingleEntryInflationData (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state))
    (r : MarkedLevelVertex state) (a : state.carrier) (member : markedLevelLabel state a = r) :
    (∃ b, ¬ (markedLevelLabel state b = r) ∧ singleEntryInflationRelation data a b) ↔ ∃ s, data.outgoing a s := by
  constructor
  · rintro ⟨b, outside, edge⟩
    rcases edge with internal | crossed
    · exact False.elim (outside ((data.internal_supported a b internal).symm.trans member))
    · exact ⟨markedLevelLabel state b, crossed.2.2⟩
  · rintro ⟨s, outgoing⟩
    have support := data.outgoing_supported a s outgoing
    have different : markedLevelLabel state a ≠ s := support.1
    refine ⟨markedLevelEntry state s, ?_, ?_⟩
    · intro inside
      have same : s = r := (marked_level_entry_spec state s).1.symm.trans inside
      exact different (member.trans same.symm)
    · exact ((single_entry_inflation_outgoing_iff data
        (fun s => (marked_level_entry_spec state s).1) (marked_level_relation_loopless state) a s).mpr outgoing).1

theorem marked_tower_placement_internal_relation (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (a b : state.carrier)
    (same : markedLevelLabel state a = markedLevelLabel state b) :
    markedTowerPlacementRelation state loopless q ret data a b ↔ state.relation a b := by
  have first := single_entry_inflation_internal_iff data.val a b
  have second := single_entry_inflation_internal_iff (markedTowerLevelData state loopless) a b
  rw [data.property.1] at first
  rw [marked_tower_original_relation_recovered] at second
  exact ⟨fun edge => (second.mpr (first.mp ⟨edge, same⟩)).1,
    fun edge => (first.mpr (second.mp ⟨edge, same⟩)).1⟩

/-- ALL return blocks retain every internal arc and every individual
physical vertex's exit bit. There is no count-only substitution. -/
theorem marked_tower_placement_all_return_relations (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (r : MarkedLevelVertex state) :
    returnRelation (markedTowerPlacementRelation state loopless q ret data)
      (fun a => markedLevelLabel state a = r) ⟨markedLevelEntry state r, (marked_level_entry_spec state r).1⟩ =
      returnRelation state.relation (fun a => markedLevelLabel state a = r)
        ⟨markedLevelEntry state r, (marked_level_entry_spec state r).1⟩ := by
  funext a b
  apply propext
  cases a with
  | none => cases b <;> exact Iff.rfl
  | some a =>
    cases b with
    | some b =>
      exact marked_tower_placement_internal_relation state loopless q ret data a.val b.val
        (a.property.trans b.property.symm)
    | none =>
      change (∃ b, ¬ (markedLevelLabel state b = r) ∧ singleEntryInflationRelation data.val a.val b) ↔
        ∃ b, ¬ (markedLevelLabel state b = r) ∧ state.relation a.val b
      exact (marked_tower_data_exterior_exit_iff state data.val r a.val a.property).trans
        ((data.property.2.2.2 a.val).trans (marked_tower_child_exit_iff state loopless r a.val a.property))

theorem marked_tower_placement_child_validity_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (r : MarkedLevelVertex state)
    (x : Option {a // markedLevelLabel state a = r}) :
    T1T2Collapse (returnRelation (markedTowerPlacementRelation state loopless q ret data)
      (fun a => markedLevelLabel state a = r) ⟨markedLevelEntry state r, (marked_level_entry_spec state r).1⟩) x ↔
      T1T2Collapse (returnRelation state.relation (fun a => markedLevelLabel state a = r)
        ⟨markedLevelEntry state r, (marked_level_entry_spec state r).1⟩) x := by
  rw [marked_tower_placement_all_return_relations]

theorem marked_tower_placement_strong_and_quotient (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) :
    Strong (markedTowerPlacementRelation state loopless q ret data) ∧
      quotientRelation (markedTowerPlacementRelation state loopless q ret data) (markedLevelLabel state) = markedLevelRelation state :=
  ⟨single_entry_inflation_strong data.val (fun r => (marked_level_entry_spec state r).1)
      (marked_level_relation_loopless state) (marked_level_strong state),
    single_entry_inflation_quotient data.val (fun r => (marked_level_entry_spec state r).1) (marked_level_relation_loopless state)⟩

theorem marked_tower_placement_header_valid (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) :
    T1T2Collapse (markedTowerPlacementRelation state loopless q ret data) state.header :=
  single_entry_inflation_reducible data.val state.vertices
    (fun r => (marked_level_entry_spec state r).1) (marked_level_relation_loopless state)
    (marked_level_strong state) state.header (fun w same => (marked_level_root_fiber state w).mp same)
    (marked_level_header_valid state)

end ReducibleFlow.Formal

