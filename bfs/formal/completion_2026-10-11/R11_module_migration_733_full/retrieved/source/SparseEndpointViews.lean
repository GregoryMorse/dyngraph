module
public import SparseIntervalViews

@[expose] public section


set_option autoImplicit false

/-! Exact endpoint-index changes of the executed pool helpers. Link
patching preserves the endpoint table; geometry changes update only the
old and new interval endpoints. -/
namespace DynamicLexBFS.SparseEndpointViews
open SparseIntervalPool

theorem modify_static (state : State) (key : Nat) (f : Range → Range) :
    (SparseIntervalPool.modify state key f).1.first=state.first ∧
      (SparseIntervalPool.modify state key f).1.ends=state.ends := by
  by_cases hz : key=0
  · simp only [SparseIntervalPool.modify,ite_eq_left hz]
    exact ⟨True.intro,True.intro⟩
  · cases hr : state.ranges key <;>
      simp only [SparseIntervalPool.modify,ite_eq_right hz,hr] <;>
      exact ⟨True.intro,True.intro⟩

theorem unlink_endpoints (state : State) (key : Nat) (range : Range) :
    (unlink state key range).1.ends=SparseIntervalPool.set state.ends range.upper none := by
  let left := SparseIntervalPool.modify state range.previous (fun node => {node with following:=range.following})
  let right := SparseIntervalPool.modify left.1 range.following (fun node => {node with previous:=range.previous})
  have hl := modify_static state range.previous (fun node => {node with following:=range.following})
  have hr := modify_static left.1 range.following (fun node => {node with previous:=range.previous})
  change SparseIntervalPool.set right.1.ends range.upper none=SparseIntervalPool.set state.ends range.upper none
  rw [hr.2,hl.2]

theorem shift_endpoints (state : State) (old new : Nat) (range : Range) :
    (shift state old new range).1.ends=SparseIntervalPool.set state.ends range.upper (some new) := by
  let left := SparseIntervalPool.modify state range.previous (fun node => {node with following:=new})
  let right := SparseIntervalPool.modify left.1 range.following (fun node => {node with previous:=new})
  have hl := modify_static state range.previous (fun node => {node with following:=new})
  have hr := modify_static left.1 range.following (fun node => {node with previous:=new})
  change SparseIntervalPool.set right.1.ends range.upper (some new)=
    SparseIntervalPool.set state.ends range.upper (some new)
  rw [hr.2,hl.2]

theorem insert_endpoints (state : State) (handle : Nat) :
    (insertRange state handle).1.ends=SparseIntervalPool.set state.ends handle (some handle) := by
  have hp := modify_static state state.first (fun range => {range with previous:=handle})
  change SparseIntervalPool.set
    (SparseIntervalPool.modify state state.first (fun range => {range with previous:=handle})).1.ends
    handle (some handle)=SparseIntervalPool.set state.ends handle (some handle)
  rw [hp.2]

theorem extend_endpoints (state : State) (key upper : Nat) :
    (extend state key upper).1.ends=
      match state.ranges key with
      | none => state.ends
      | some range => SparseIntervalPool.set
          (SparseIntervalPool.set state.ends range.upper none) upper (some key) := by
  cases hr : state.ranges key <;> simp only [extend,hr]

end DynamicLexBFS.SparseEndpointViews
