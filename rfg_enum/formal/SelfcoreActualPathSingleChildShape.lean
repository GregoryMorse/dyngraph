module
public import SelfcoreActualOriginalMReturnReconstruction

@[expose] public section

/-! All original one-mark recursive paths have genuine validity and exactly
one possible fat cell. Singleton clauses are derived, not a chain grammar. -/
namespace ReducibleFlow.Formal
open Classical
universe u

theorem selfcore_actual_fat_return_path_ALL_original_marked_validity
    (original : MarkedStrongState.{u}) (valid : original.AllMarksValid)
    {target : MarkedStrongState.{u}} (path : MarkedFatReturnPath original target) :
  target.AllMarksValid := by
  induction path with
  | root => exact valid
  | step parent q different fat ih =>
    exact ((marked_level_joint_conjunction _).mp ih).2 q different fat

theorem selfcore_actual_single_mark_path_other_proper_roles_unmarked
    (original : MarkedStrongState.{u}) (m : original.carrier)
    (marks : ∀ a,original.marks a → a=original.header ∨ a=m)
    {target : MarkedStrongState.{u}} (path : MarkedFatReturnPath original target)
    (q : MarkedLevelVertex target) (different : q≠markedLevelLabel target target.header)
    (fat : MarkedLevelFatChild target q)
    (r : MarkedLevelVertex target) (proper : r≠markedLevelLabel target target.header) (other : r≠q) :
  ¬ MarkedLevelRoots target r := by
  rintro ⟨a,marked,member⟩
  obtain ⟨b,bMark,bMember⟩ := fat.2
  have aProper : a≠target.header := fun same => proper ((same ▸ member).symm)
  have bProper : b≠target.header := fun same => different ((same ▸ bMember).symm)
  have same := single_mark_actual_path_proper_marks_unique original m marks path a b marked bMark aProper bProper
  exact other (member.symm.trans ((congrArg (markedLevelLabel target) same).trans bMember))

theorem selfcore_actual_single_mark_core_path_ALL_other_cells_singleton
    (original : MarkedStrongState.{u}) (shape : CoreSelfcoreShape original) (m : original.carrier)
    (marks : ∀ a,original.marks a → a=original.header ∨ a=m)
    {target : MarkedStrongState.{u}} (path : MarkedFatReturnPath original target)
    (q : MarkedLevelVertex target) (different : q≠markedLevelLabel target target.header)
    (fat : MarkedLevelFatChild target q) :
  ∀ r,r≠q → ∀ a,markedLevelLabel target a=r → a=markedLevelEntry target r := by
  intro r other a member
  by_cases root : r=markedLevelLabel target target.header
  · have old : a=target.header := (marked_level_root_fiber target a).mp (member.trans root)
    have entry : markedLevelEntry target r=target.header := root ▸ marked_level_entry_root target
    exact old.trans entry.symm
  have unmarked := selfcore_actual_single_mark_path_other_proper_roles_unmarked
    original m marks path q different fat r root other
  rcases original_tower_all_path_recovery original path with same | ⟨node,iso,roots,movedMarks⟩
  · cases same
    have clean : ∀ a,markedLevelLabel original a=r → ¬ original.marks a :=
      fun a member marked => unmarked ⟨a,marked,member⟩
    obtain ⟨x,singleton⟩ := shape (fun a => markedLevelLabel original a=r) (markedLevelEntry original r)
      (marked_level_child_original_descent original r root) (fun selected => root selected.symm) clean
    have selected := (Iff.of_eq (congrFun singleton a)).mp member
    have entry := (Iff.of_eq (congrFun singleton (markedLevelEntry original r))).mp (marked_level_entry_spec original r).1
    exact selected.trans entry.symm
  · let physical := node.returnState original
    let moved := markedLevelTransportChild target physical iso r
    have proper := marked_level_transport_child_nonroot target physical iso roots r root
    have noMark : ¬ MarkedLevelRoots physical moved := by
      rintro ⟨v,marked,selected⟩
      have oldMark : target.marks (iso.backward v) := by
        apply (movedMarks (iso.backward v)).mpr
        simpa only [iso.right_inverse] using marked
      have oldMember : markedLevelLabel target (iso.backward v)=r := by
        apply (marked_level_transport_child_fiber target physical iso roots r root (iso.backward v)).mpr
        simpa only [iso.right_inverse] using selected
      exact unmarked ⟨iso.backward v,oldMark,oldMember⟩
    have singleton := original_tower_core_unmarked_fiber_singleton original shape node moved proper noMark
    have movedMember := (marked_level_transport_child_fiber target physical iso roots r root a).mp member
    have recovered := (singleton (iso.forward a)).mp movedMember
    have entry := marked_level_transport_child_entry target physical iso roots r root
    exact iso_injective iso (recovered.trans entry.symm)

end ReducibleFlow.Formal

