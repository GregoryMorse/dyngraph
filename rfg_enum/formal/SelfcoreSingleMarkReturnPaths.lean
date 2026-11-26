module
public import SelfcoreSingleMarkLevelShape

@[expose] public section

/-! The literal one-proper-mark family has at most one recursive marked-fat
child at EVERY actual return-path node, derived from original physical marks. -/
namespace ReducibleFlow.Formal
universe u

theorem original_node_single_mark_unique (state : MarkedStrongState.{u}) (m : state.carrier)
    (marks : ∀ a, state.marks a → a = state.header ∨ a = m) (node : OriginalTowerReturnNode state)
    (a b : (node.returnState state).carrier)
    (first : (node.returnState state).marks a) (second : (node.returnState state).marks b) : a = b := by
  cases a with
  | none => exact False.elim first
  | some a =>
    cases b with
    | none => exact False.elim second
    | some b =>
      have aEq : a.val = m := by
        rcases marks a.val first.1 with root | proper
        · exact False.elim (node.outsideHeader (root ▸ a.property))
        · exact proper
      have bEq : b.val = m := by
        rcases marks b.val second.1 with root | proper
        · exact False.elim (node.outsideHeader (root ▸ b.property))
        · exact proper
      exact congrArg some (Subtype.ext (aEq.trans bEq.symm))

theorem single_mark_actual_path_proper_marks_unique (state : MarkedStrongState.{u}) (m : state.carrier)
    (marks : ∀ a, state.marks a → a = state.header ∨ a = m)
    {target : MarkedStrongState.{u}} (path : MarkedFatReturnPath state target)
    (a b : target.carrier) (first : target.marks a) (second : target.marks b)
    (firstProper : a ≠ target.header) (secondProper : b ≠ target.header) : a = b := by
  rcases original_tower_all_path_recovery state path with root | ⟨node, iso, roots, movedMarks⟩
  · cases root
    have aEq : a = m := (marks a first).resolve_left firstProper
    have bEq : b = m := (marks b second).resolve_left secondProper
    exact aEq.trans bEq.symm
  · exact iso_injective iso (original_node_single_mark_unique state m marks node (iso.forward a) (iso.forward b)
      ((movedMarks a).mp first) ((movedMarks b).mp second))

/-- ALL actual levels of the one-proper-mark recursion have at most one
child slot; the source's chain domain is derived without a grammar premise. -/
theorem single_mark_actual_path_child_unique (state : MarkedStrongState.{u}) (m : state.carrier)
    (marks : ∀ a, state.marks a → a = state.header ∨ a = m)
    {target : MarkedStrongState.{u}} (path : MarkedFatReturnPath state target)
    (q r : MarkedLevelVertex target) (first : markedLevelChildSlots target q)
    (second : markedLevelChildSlots target r) : q = r := by
  obtain ⟨a, aMark, aq⟩ := first.2.2
  obtain ⟨b, bMark, br⟩ := second.2.2
  have aProper : a ≠ target.header := by
    intro same
    exact first.1 ((same ▸ aq).symm)
  have bProper : b ≠ target.header := by
    intro same
    exact second.1 ((same ▸ br).symm)
  have same := single_mark_actual_path_proper_marks_unique state m marks path a b aMark bMark aProper bProper
  exact aq.symm.trans ((congrArg (markedLevelLabel target) same).trans br)

end ReducibleFlow.Formal

