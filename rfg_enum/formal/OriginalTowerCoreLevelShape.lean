module
public import OriginalTowerProperChildren
public import SelfcoreSingleMarkReturnPaths

@[expose] public section

/-! Exact ordinary SCC shape at EVERY recovered original return node,
derived from the ORIGINAL core predicate and genuine original descents. -/
namespace ReducibleFlow.Formal
universe u

theorem original_tower_core_unmarked_fiber_singleton (state : MarkedStrongState.{u})
    (shape : CoreSelfcoreShape state) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q ≠ markedLevelLabel (node.returnState state) (node.returnState state).header)
    (unmarked : ¬ MarkedLevelRoots (node.returnState state) q) :
    ∀ v, markedLevelLabel (node.returnState state) v = q ↔ v = markedLevelEntry (node.returnState state) q := by
  let child := node.returnState state
  by_cases fresh : q = markedLevelLabel child none
  · have entryNone : markedLevelEntry child q = none := by
      apply (original_tower_return_fresh_fiber state node _).mp
      exact (marked_level_entry_spec child q).1.trans fresh
    intro v
    rw [entryNone, fresh]
    exact original_tower_return_fresh_fiber state node v
  · obtain ⟨next, d, entry, region, value⟩ := original_tower_proper_child_node_exists state node q different fresh
    have clean : ∀ v, next.region v → ¬ state.marks v := by
      intro v inside marked
      have physical : originalTowerChildRegion state node q v := region ▸ inside
      obtain ⟨a, same, member⟩ := physical
      have parentNe : a ≠ node.entry := by
        intro equal
        have root : markedLevelLabel child child.header = q := by
          rw [equal] at member
          exact member
        exact different root.symm
      have oldMark : state.marks a.val := same ▸ marked
      exact unmarked ⟨some a, ⟨oldMark, parentNe⟩, member⟩
    obtain ⟨x, singleton⟩ := shape next.region next.entry.val next.descent next.outsideHeader clean
    have dEq : d.val = x := by
      have selected := (Iff.of_eq (congrFun singleton next.entry.val)).mp next.entry.property
      exact value.symm.trans selected
    intro v
    constructor
    · intro member
      cases v with
      | none => exact False.elim (fresh member.symm)
      | some a =>
        have inside : next.region a.val := region.symm ▸ (show originalTowerChildRegion state node q a.val from ⟨a, rfl, member⟩)
        have aEq := (Iff.of_eq (congrFun singleton a.val)).mp inside
        exact (congrArg some (Subtype.ext (aEq.trans dEq.symm))).trans entry.symm
    · intro same
      exact same.symm ▸ (marked_level_entry_spec child q).1

/-- A physical fat cell at any original-node level must carry an actual
proper mark; ordinary filler cells cannot conceal clean fat blocks. -/
theorem original_tower_core_physical_fat_marked (state : MarkedStrongState.{u})
    (shape : CoreSelfcoreShape state) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q ≠ markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : ∃ a b, markedLevelLabel (node.returnState state) a = q ∧
      markedLevelLabel (node.returnState state) b = q ∧ a ≠ b) :
    MarkedLevelFatChild (node.returnState state) q := by
  refine ⟨fat, ?_⟩
  apply Classical.byContradiction
  intro unmarked
  have singleton := original_tower_core_unmarked_fiber_singleton state shape node q different unmarked
  obtain ⟨a, b, first, second, ne⟩ := fat
  exact ne ((singleton a).mp first |>.trans ((singleton b).mp second).symm)

end ReducibleFlow.Formal

