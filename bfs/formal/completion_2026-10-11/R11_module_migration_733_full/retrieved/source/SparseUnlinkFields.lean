module
public import SparseOptionalLinks

@[expose] public section


set_option autoImplicit false

/-! The executed neighbor edits and record deletion project to exact
raw link fields. Null neighbors use the separately stored head/tail. -/
namespace DynamicLexBFS.SparseUnlinkFields
open SparseIntervalPool SparseLinkViews

theorem fields (state : State) (key : Nat) (range : Range)
    (hp : range.previous=0 ∨ ∃ node, state.ranges range.previous=some node)
    (hn : range.following=0 ∨ ∃ node, state.ranges range.following=some node) :
    next (unlink state key range).1=
        set (if range.previous=0 then next state
          else set (next state) range.previous range.following) key 0 ∧
      previous (unlink state key range).1=
        set (if range.following=0 then previous state
          else set (previous state) range.following range.previous) key 0 := by
  let left := SparseIntervalPool.modify state range.previous
    (fun node => {node with following:=range.following})
  have hl := SparseOptionalLinks.next_optional state range.previous range.following hp
  have hright : range.following=0 ∨ ∃ node, left.1.ranges range.following=some node := by
    rcases hn with hz | ⟨node,hnode⟩
    · exact Or.inl hz
    · exact Or.inr (SparseOptionalLinks.present_after_modify state range.previous
        range.following _ node hnode)
  let right := SparseIntervalPool.modify left.1 range.following
    (fun node => {node with previous:=range.previous})
  have hr := SparseOptionalLinks.previous_optional left.1 range.following range.previous hright
  constructor
  · change field (set right.1.ranges key none) Range.following=_
    rw [field_set]
    change set (next right.1) key 0=_
    rw [hr.2,hl.1]
  · change field (set right.1.ranges key none) Range.previous=_
    rw [field_set]
    change set (previous right.1) key 0=_
    rw [hr.1,hl.2]

theorem head (state : State) (key : Nat) (range : Range) :
    (unlink state key range).1.first=
      if range.previous=0 then range.following else state.first := rfl

end DynamicLexBFS.SparseUnlinkFields
