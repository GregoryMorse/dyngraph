module
public import SparseOptionalLinks

@[expose] public section


set_option autoImplicit false

/-! The new range record and the old head's previous field are the exact
field changes made by insertion at the free-list head. -/
namespace DynamicLexBFS.SparseInsertFields
open SparseIntervalPool SparseLinkViews

theorem fields (state : State) (handle : Nat)
    (hh : state.first=0 ∨ ∃ range, state.ranges state.first=some range) :
    next (insertRange state handle).1=set (next state) handle state.first ∧
      previous (insertRange state handle).1=
        set (if state.first=0 then previous state
          else set (previous state) state.first handle) handle 0 := by
  let patched := SparseIntervalPool.modify state state.first (fun node => {node with previous:=handle})
  have hp := SparseOptionalLinks.previous_optional state state.first handle hh
  constructor
  · change field (set patched.1.ranges handle (some ⟨handle,0,state.first⟩)) Range.following=_
    rw [field_set]
    change set (next patched.1) handle state.first=_
    rw [hp.2]
  · change field (set patched.1.ranges handle (some ⟨handle,0,state.first⟩)) Range.previous=_
    rw [field_set]
    change set (previous patched.1) handle 0=_
    rw [hp.1]

theorem head (state : State) (handle : Nat) : (insertRange state handle).1.first=handle := rfl

end DynamicLexBFS.SparseInsertFields
