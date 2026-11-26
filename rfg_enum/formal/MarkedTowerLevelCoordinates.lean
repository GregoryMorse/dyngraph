module
public import MarkedLevelNativeTreeConjunction
public import SingleEntryInflationBijection
public import RefinedExitLiftPolynomials

@[expose] public section

/-! Actual canonical level extraction retains EVERY original internal
and cross-cell arc. Cross-cell targets are physical entries; exit-matrix
columns are child vertices, not parent target slots. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def markedTowerLevelGraph (state : MarkedStrongState.{u}) (loopless : Loopless state.relation) :
    SingleEntryInflationGraph (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state) :=
  ⟨state.relation, loopless, (marked_level_partition state).fibers,
    (marked_level_partition state).localHU, (marked_level_partition state).commonEntry, rfl⟩

noncomputable def markedTowerLevelData (state : MarkedStrongState.{u}) (loopless : Loopless state.relation) :
    SingleEntryInflationData (markedLevelRelation state) (markedLevelLabel state) (markedLevelEntry state) :=
  singleEntryInflationGraphToData (fun q => (marked_level_entry_spec state q).1) (markedTowerLevelGraph state loopless)

theorem marked_tower_original_relation_recovered (state : MarkedStrongState.{u}) (loopless : Loopless state.relation) :
    singleEntryInflationRelation (markedTowerLevelData state loopless) = state.relation := by
  have inverse := single_entry_inflation_graph_roundtrip
    (fun q => (marked_level_entry_spec state q).1) (marked_level_relation_loopless state)
    (markedTowerLevelGraph state loopless)
  exact congrArg Subtype.val inverse

theorem marked_tower_outgoing_physical_edge (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (a : state.carrier) (q : MarkedLevelVertex state) :
    (markedTowerLevelData state loopless).outgoing a q ↔
      markedLevelLabel state a ≠ q ∧ state.relation a (markedLevelEntry state q) := Iff.rfl

def MarkedTowerTargetSlot (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state)
    (ret : Option (MarkedLevelVertex state)) :=
  {r : MarkedLevelVertex state // markedLevelRelation state q r ∧ ret ≠ some r}

def MarkedTowerExitSource (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) :=
  {a : state.carrier // markedLevelLabel state a = q ∧ ∃ r, (markedTowerLevelData state loopless).outgoing a r}

def MarkedTowerAboveExit (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (ret : Option (MarkedLevelVertex state)) (a : state.carrier) : Prop :=
  ∃ r, ret = some r ∧ (markedTowerLevelData state loopless).outgoing a r

noncomputable def markedTowerPhysicalExitEdges (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state)) :
    ExitLiftEdges (MarkedTowerTargetSlot state q ret) (MarkedTowerExitSource state loopless q)
      (fun a => ¬ MarkedTowerAboveExit state loopless ret a.val) := by
  let data := markedTowerLevelData state loopless
  refine ⟨fun a target => data.outgoing a.val target.val, ?_, ?_⟩
  · intro target
    obtain ⟨a, aq, edge⟩ := data.outgoing_covered q target.val target.property.1
    exact ⟨⟨a, aq, target.val, edge⟩, edge⟩
  · intro a mandatory
    obtain ⟨r, edge⟩ := a.property.2
    have physical : ret ≠ some r := fun same => mandatory ⟨r, same, edge⟩
    have target : markedLevelRelation state q r := by
      have supported := data.outgoing_supported a.val r edge
      rw [a.property.1] at supported
      exact supported
    exact ⟨⟨r, target, physical⟩, edge⟩

/-- The derived lift matrix preserves the literal physical direction:
child a emits into the actual entry of parent target slot r. -/
theorem marked_tower_exit_matrix_physical_edge (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (a : MarkedTowerExitSource state loopless q) (target : MarkedTowerTargetSlot state q ret) :
    (markedTowerPhysicalExitEdges state loopless q ret).val a target ↔
      state.relation a.val (markedLevelEntry state target.val) := by
  change (markedTowerLevelData state loopless).outgoing a.val target.val ↔ _
  rw [marked_tower_outgoing_physical_edge]
  have different : markedLevelLabel state a.val ≠ target.val := by
    rw [a.property.1]
    exact target.property.1.1
  exact ⟨fun edge => edge.2, fun edge => ⟨different, edge⟩⟩

end ReducibleFlow.Formal

