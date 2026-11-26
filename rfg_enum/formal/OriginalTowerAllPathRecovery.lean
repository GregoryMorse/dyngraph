module
public import OriginalTowerNodeStepBinding

@[expose] public section

/-! Every actual marked-fat return path is either the original root or a
valid ORIGINAL physical hierarchy-node return state, up to a full marked iso. -/
namespace ReducibleFlow.Formal
universe u

theorem original_tower_all_path_recovery (original : MarkedStrongState.{u}) {target : MarkedStrongState.{u}}
    (path : MarkedFatReturnPath original target) :
    target = original ∨ ∃ node : OriginalTowerReturnNode original,
      ∃ iso : GraphIso target.relation (node.returnState original).relation,
        iso.forward target.header = (node.returnState original).header ∧
        ∀ v, target.marks v ↔ (node.returnState original).marks (iso.forward v) := by
  induction path with
  | root => exact Or.inl rfl
  | @step current previous q different fat ih =>
    right
    rcases ih with same | ⟨node, iso, roots, marks⟩
    · cases same
      let node := originalTowerLevelChildNode original q different
      have same := original_tower_level_child_state_exact original q different
      rw [← same]
      exact ⟨node, GraphIso.refl _, rfl, fun _ => Iff.rfl⟩
    · let physical := node.returnState original
      let r := markedLevelTransportChild current physical iso q
      have ne := marked_level_transport_child_nonroot current physical iso roots q different
      have fatPhysical := (marked_level_transport_child_fat current physical iso roots marks q different).mp fat
      let childIso := markedLevelChildStateIso current physical iso roots q different
      have childBinding := marked_level_child_state_root_marks current physical iso roots marks q different
      obtain ⟨next, _, nextIso, nextRoot, nextMarks⟩ := original_tower_node_step_binding original node r ne fatPhysical
      let composed := childIso.trans nextIso
      refine ⟨next, composed, ?_, ?_⟩
      · exact (congrArg nextIso.forward childBinding.1).trans nextRoot
      · intro v
        exact (childBinding.2 v).trans (nextMarks (childIso.forward v))

/-- Every recovered ORIGINAL node carries an actual complete original
ancestor frame; arbitrary-depth paths have no missing frame premise. -/
theorem original_tower_all_path_ancestor_recovery (original : MarkedStrongState.{u})
    {target : MarkedStrongState.{u}} (path : MarkedFatReturnPath original target) :
    target = original ∨ ∃ node : OriginalTowerReturnNode original,
      ∃ iso : GraphIso target.relation (node.returnState original).relation,
        iso.forward target.header = (node.returnState original).header ∧
        (∀ v, target.marks v ↔ (node.returnState original).marks (iso.forward v)) ∧
        ∃ depth, ∃ frame : TowerPhysicalAncestorFrame original depth,
          frame.region depth = node.region ∧ frame.header depth = node.entry.val := by
  rcases original_tower_all_path_recovery original path with root | ⟨node, iso, roots, marks⟩
  · exact Or.inl root
  · obtain ⟨depth, frame, region, header⟩ := tower_canonical_ancestor_frame_exists original node.descent
    exact Or.inr ⟨node, iso, roots, marks, depth, frame, region, header⟩

end ReducibleFlow.Formal

