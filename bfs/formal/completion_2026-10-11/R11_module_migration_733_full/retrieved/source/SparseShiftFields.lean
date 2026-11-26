module
public import SparseOptionalLinks

@[expose] public section


set_option autoImplicit false

/-! Both neighbor edits and both source/destination record writes are
included in the executed shift's raw-field projection. -/
namespace DynamicLexBFS.SparseShiftFields
open SparseIntervalPool SparseLinkViews

theorem fields (state : State) (old fresh : Nat) (range : Range)
    (hp : range.previous=0 ∨ ∃ node, state.ranges range.previous=some node)
    (hn : range.following=0 ∨ ∃ node, state.ranges range.following=some node) :
    next (shift state old fresh range).1=
        set (set (if range.previous=0 then next state
          else set (next state) range.previous fresh) old 0) fresh range.following ∧
      previous (shift state old fresh range).1=
        set (set (if range.following=0 then previous state
          else set (previous state) range.following fresh) old 0) fresh range.previous := by
  let left := SparseIntervalPool.modify state range.previous
    (fun node => {node with following:=fresh})
  have hl := SparseOptionalLinks.next_optional state range.previous fresh hp
  have hright : range.following=0 ∨ ∃ node, left.1.ranges range.following=some node := by
    rcases hn with hz | ⟨node,hnode⟩
    · exact Or.inl hz
    · exact Or.inr (SparseOptionalLinks.present_after_modify state range.previous
        range.following _ node hnode)
  let right := SparseIntervalPool.modify left.1 range.following
    (fun node => {node with previous:=fresh})
  have hr := SparseOptionalLinks.previous_optional left.1 range.following fresh hright
  constructor
  · change field (set (set right.1.ranges old none) fresh (some range)) Range.following=_
    rw [field_set,field_set]
    change set (set (next right.1) old 0) fresh range.following=_
    rw [hr.2,hl.1]
  · change field (set (set right.1.ranges old none) fresh (some range)) Range.previous=_
    rw [field_set,field_set]
    change set (set (previous right.1) old 0) fresh range.previous=_
    rw [hr.1,hl.2]

theorem head (state : State) (old fresh : Nat) (range : Range) :
    (shift state old fresh range).1.first=if range.previous=0 then fresh else state.first := rfl

end DynamicLexBFS.SparseShiftFields
