module
public import MarkedTowerPlacementSccRecovery

@[expose] public section

/-! Complete root-validity preservation for independent placements.
The peel regions and entries are RECOVERED from the decoded graph;
the full quotient and EVERY child return graph have already been proved
unchanged. No original marked-validity premise is required. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def markedTowerRecoveredPeelBlock (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (t : state.carrier) (different : t ≠ state.header) :
    MarkedPeelBlock (markedTowerPlacementState state loopless q ret data) := by
  let assembled := markedTowerPlacementState state loopless q ret data
  let r := markedLevelLabel state t
  have entry := (marked_level_entry_spec state r).1
  have partition := marked_tower_placement_entry_partition state loopless q ret data
  have ports : ∀ a b, ¬ (markedLevelLabel state a = r) → markedLevelLabel state b = r →
      assembled.relation a b → b = markedLevelEntry state r := by
    intro a b outside inside edge
    exact (partition.commonEntry a b edge (fun same => outside (same.trans inside))).trans
      (congrArg (markedLevelEntry state) inside)
  have region : (fun a => markedLevelLabel state a = r) = DeletedSCC assembled.relation assembled.header t :=
    (marked_level_child_fiber state t different).trans
      (marked_tower_placement_actual_SCCs_recovered state loopless q ret data t).symm
  have sccPorts : ∀ a b, ¬ DeletedSCC assembled.relation assembled.header t a →
      DeletedSCC assembled.relation assembled.header t b → assembled.relation a b → b = markedLevelEntry state r := by
    rw [← region]
    exact ports
  refine ⟨(fun a => markedLevelLabel state a = r), ⟨markedLevelEntry state r, entry⟩,
    (fun member => different ((marked_level_root_fiber state t).mp member.symm)), ports, ?_, ?_⟩
  · intro a b ha hb
    have path := partition.fibers a b (ha.trans hb.symm)
    rw [ha] at path
    exact path
  · intro a b ha hb edge xs path
    have first := (Iff.of_eq (congrFun region a)).mp ha
    have second : ¬ DeletedSCC assembled.relation assembled.header t b :=
      fun member => hb ((Iff.of_eq (congrFun region b)).mpr member)
    exact (top_block_escape sccPorts ((Iff.of_eq (congrFun region (markedLevelEntry state r))).mp entry)
      first second edge path).2

/-- EVERY physical root, marked or not, has exactly its original validity
under any admissible independent current-level placement. -/
theorem marked_tower_placement_root_validity_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) (x : state.carrier) :
    T1T2Collapse (markedTowerPlacementRelation state loopless q ret data) x ↔ T1T2Collapse state.relation x := by
  let assembled := markedTowerPlacementState state loopless q ret data
  by_cases root : x = state.header
  · rw [root]
    exact ⟨fun _ => state.headerValid, fun _ => assembled.headerValid⟩
  · let block := markedTowerRecoveredPeelBlock state loopless q ret data x root
    have oldSplit := marked_level_mark_peel_iff state x root
    have entryIff := strong_entry_partition_entry_validity_iff state.vertices
      (marked_tower_placement_entry_partition state loopless q ret data) assembled.strong (markedLevelLabel state x)
    rw [(marked_tower_placement_strong_and_quotient state loopless q ret data).2] at entryIff
    have blockIff := common_entry_header_quotient_iff assembled.vertices block.entry assembled.header
      block.commonEntry assembled.strong block.strong block.outsideHeader assembled.headerValid
    constructor
    · intro valid
      apply oldSplit.mpr
      have full := quotient_reducible state.vertices.elements state.vertices.complete
        (fun r => ⟨markedLevelEntry state r, (marked_level_entry_spec state r).1⟩)
        (marked_tower_placement_entry_partition state loopless q ret data).fibers (assembled.strong x) valid
      rw [(marked_tower_placement_strong_and_quotient state loopless q ret data).2] at full
      refine ⟨full, ?_⟩
      intro _
      have inner := ((peel_reducible_iff (E := assembled.relation) (S := block.region)
        (b := block.entry) (h := assembled.header) (x := ⟨x, rfl⟩) assembled.vertices.elements assembled.vertices.complete
        block.commonEntry assembled.strong block.strong block.outsideHeader block.escape).mp valid).2
      change T1T2Collapse (returnRelation (markedTowerPlacementRelation state loopless q ret data)
        (fun a => markedLevelLabel state a = markedLevelLabel state x)
        ⟨markedLevelEntry state (markedLevelLabel state x), (marked_level_entry_spec state _).1⟩) (some ⟨x, rfl⟩) at inner
      rw [marked_tower_placement_all_return_relations] at inner
      exact inner
    · intro valid
      have split := oldSplit.mp valid
      have entryValid := entryIff.mpr split.1
      by_cases isEntry : x = markedLevelEntry state (markedLevelLabel state x)
      · exact isEntry.symm ▸ entryValid
      · have inner : T1T2Collapse (returnRelation assembled.relation block.region block.entry) (some ⟨x, rfl⟩) := by
          change T1T2Collapse (returnRelation (markedTowerPlacementRelation state loopless q ret data)
            (fun a => markedLevelLabel state a = markedLevelLabel state x)
            ⟨markedLevelEntry state (markedLevelLabel state x), (marked_level_entry_spec state _).1⟩) (some ⟨x, rfl⟩)
          rw [marked_tower_placement_all_return_relations]
          exact split.2 isEntry
        exact (peel_reducible_iff (E := assembled.relation) (S := block.region)
        (b := block.entry) (h := assembled.header) (x := ⟨x, rfl⟩) assembled.vertices.elements assembled.vertices.complete
          block.commonEntry assembled.strong block.strong block.outsideHeader block.escape).mpr
          ⟨blockIff.mp entryValid, inner⟩

theorem marked_tower_placement_joint_validity_iff (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (q : MarkedLevelVertex state) (ret : Option (MarkedLevelVertex state))
    (data : MarkedTowerPlacementData state loopless q ret) :
    (markedTowerPlacementState state loopless q ret data).AllMarksValid ↔ state.AllMarksValid := by
  constructor
  · intro all x marked
    exact (marked_tower_placement_root_validity_iff state loopless q ret data x).mp (all x marked)
  · intro all x marked
    exact (marked_tower_placement_root_validity_iff state loopless q ret data x).mpr (all x marked)

end ReducibleFlow.Formal

