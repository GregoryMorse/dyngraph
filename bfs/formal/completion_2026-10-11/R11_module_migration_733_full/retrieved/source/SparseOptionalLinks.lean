module
public import SparseLinkViews

@[expose] public section


set_option autoImplicit false

/-! Null neighbors are skipped; real neighbors are edited through their
actual range records. Presence is preserved by link-only modifications. -/
namespace DynamicLexBFS.SparseOptionalLinks
open SparseIntervalPool SparseLinkViews

theorem present_after_modify (state : State) (key query : Nat) (f : Range → Range)
    (node : Range) (hq : state.ranges query=some node) :
    ∃ result, (SparseIntervalPool.modify state key f).1.ranges query=some result := by
  by_cases hz : key=0
  · exact ⟨node,by simpa only [SparseIntervalPool.modify,ite_eq_left hz] using hq⟩
  · cases hk : state.ranges key with
    | none => exact ⟨node,by simpa only [SparseIntervalPool.modify,ite_eq_right hz,hk] using hq⟩
    | some old =>
      rw [modify_present state key old f hz hk]
      by_cases he : query=key
      · subst query
        exact ⟨f old,SparseIntervalPool.set_same _ _ _⟩
      · refine ⟨node,?_⟩
        change SparseIntervalPool.set state.ranges key (some (f old)) query=some node
        rw [SparseIntervalPool.set_other _ _ _ _ he]
        exact hq

theorem next_optional (state : State) (key value : Nat)
    (hk : key=0 ∨ ∃ range, state.ranges key=some range) :
    next (SparseIntervalPool.modify state key (fun node => {node with following:=value})).1=
        (if key=0 then next state else SparseIntervalPool.set (next state) key value) ∧
      previous (SparseIntervalPool.modify state key (fun node => {node with following:=value})).1=
        previous state := by
  by_cases hz : key=0
  · simpa only [SparseIntervalPool.modify,ite_eq_left hz] using
      (show next state=next state ∧ previous state=previous state from ⟨rfl,rfl⟩)
  · obtain ⟨range,hr⟩ := hk.resolve_left hz
    simpa only [ite_eq_right hz] using modify_next state key value range hz hr

theorem previous_optional (state : State) (key value : Nat)
    (hk : key=0 ∨ ∃ range, state.ranges key=some range) :
    previous (SparseIntervalPool.modify state key (fun node => {node with previous:=value})).1=
        (if key=0 then previous state else SparseIntervalPool.set (previous state) key value) ∧
      next (SparseIntervalPool.modify state key (fun node => {node with previous:=value})).1=
        next state := by
  by_cases hz : key=0
  · simpa only [SparseIntervalPool.modify,ite_eq_left hz] using
      (show previous state=previous state ∧ next state=next state from ⟨rfl,rfl⟩)
  · obtain ⟨range,hr⟩ := hk.resolve_left hz
    simpa only [ite_eq_right hz] using modify_previous state key value range hz hr

end DynamicLexBFS.SparseOptionalLinks
