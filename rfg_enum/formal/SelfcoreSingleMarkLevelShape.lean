module
public import OriginalTowerAllPathRecovery

@[expose] public section

/-! Exact level shape of the one-proper-mark selfcore family. Unmarked
fat SCCs are ruled out by ORIGINAL core hierarchy shape, not grammar tests. -/
namespace ReducibleFlow.Formal
universe u

theorem selfcore_level_physical_fat_marked (state : MarkedStrongState.{u})
    (shape : CoreSelfcoreShape state) (q : MarkedLevelVertex state)
    (different : q ≠ markedLevelLabel state state.header)
    (fat : ∃ a b, markedLevelLabel state a = q ∧ markedLevelLabel state b = q ∧ a ≠ b) :
    MarkedLevelFatChild state q := by
  refine ⟨fat, ?_⟩
  apply Classical.byContradiction
  intro absent
  have clean : ∀ a, markedLevelLabel state a = q → ¬ state.marks a :=
    fun a member marked => absent ⟨a, marked, member⟩
  obtain ⟨x, singleton⟩ := shape (fun a => markedLevelLabel state a = q) (markedLevelEntry state q)
    (marked_level_child_original_descent state q different) (fun member => different member.symm) clean
  obtain ⟨a, b, first, second, ne⟩ := fat
  have ax := (Iff.of_eq (congrFun singleton a)).mp first
  have bx := (Iff.of_eq (congrFun singleton b)).mp second
  exact ne (ax.trans bx.symm)

theorem single_proper_mark_level_role (state : MarkedStrongState.{u}) (m : state.carrier)
    (marks : ∀ a, state.marks a → a = state.header ∨ a = m)
    (q : MarkedLevelVertex state)
    (role : markedLevelSingletonMarks state q ∨ markedLevelChildSlots state q) :
    q = markedLevelLabel state m := by
  obtain ⟨different, a, marked, member⟩ := (marked_level_native_seeds_iff state q).mp role
  rcases marks a marked with root | proper
  · have bad : markedLevelLabel state state.header = q := root ▸ member
    exact False.elim (different bad.symm)
  · exact (proper ▸ member).symm

/-- Every ordinary level cell in the literal one-proper-mark core is the
singleton at its canonical physical entry. Only the mark's cell can be fat. -/
theorem selfcore_single_mark_other_cell_singleton (state : MarkedStrongState.{u})
    (shape : CoreSelfcoreShape state) (m : state.carrier)
    (marks : ∀ a, state.marks a → a = state.header ∨ a = m)
    (q : MarkedLevelVertex state) (different : q ≠ markedLevelLabel state state.header)
    (notMark : q ≠ markedLevelLabel state m) :
    ∀ a, markedLevelLabel state a = q ↔ a = markedLevelEntry state q := by
  have clean : ∀ a, markedLevelLabel state a = q → ¬ state.marks a := by
    intro a member marked
    rcases marks a marked with root | proper
    · exact different ((root ▸ member).symm)
    · exact notMark ((proper ▸ member).symm)
  obtain ⟨x, singleton⟩ := shape (fun a => markedLevelLabel state a = q) (markedLevelEntry state q)
    (marked_level_child_original_descent state q different) (fun member => different member.symm) clean
  have entryEq := (Iff.of_eq (congrFun singleton (markedLevelEntry state q))).mp (marked_level_entry_spec state q).1
  intro a
  have membership := Iff.of_eq (congrFun singleton a)
  rw [← entryEq] at membership
  exact membership

/-- The source's single-child chain constraint follows from the literal
core predicate and original mark set; it is not a grammar hypothesis. -/
theorem selfcore_single_mark_fat_child_unique (state : MarkedStrongState.{u})
    (shape : CoreSelfcoreShape state) (m : state.carrier)
    (marks : ∀ a, state.marks a → a = state.header ∨ a = m)
    (q r : MarkedLevelVertex state)
    (qProper : q ≠ markedLevelLabel state state.header) (rProper : r ≠ markedLevelLabel state state.header)
    (qFat : ∃ a b, markedLevelLabel state a = q ∧ markedLevelLabel state b = q ∧ a ≠ b)
    (rFat : ∃ a b, markedLevelLabel state a = r ∧ markedLevelLabel state b = r ∧ a ≠ b) : q = r := by
  have qMarked := selfcore_level_physical_fat_marked state shape q qProper qFat
  have rMarked := selfcore_level_physical_fat_marked state shape r rProper rFat
  have qRole := single_proper_mark_level_role state m marks q (Or.inr ⟨qProper, qMarked⟩)
  have rRole := single_proper_mark_level_role state m marks r (Or.inr ⟨rProper, rMarked⟩)
  exact qRole.trans rRole.symm

end ReducibleFlow.Formal

