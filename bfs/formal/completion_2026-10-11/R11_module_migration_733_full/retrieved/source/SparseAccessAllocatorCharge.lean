module
public import SparseAccessAllocatorResult
public import SparseAccessTrace

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.SparseAccessAllocatorCharge
open SparseIntervalPool SparseAccessProgram

theorem modify (state : State) (key : Nat) (f : Range → Range) :
    (run (SparseAccessAllocator.modify key f) state).2.2≤3 := by
  by_cases hz : key=0
  · simp only [SparseAccessAllocator.modify,run,ite_eq_left hz];omega
  · cases hr : state.ranges key <;> simp only [SparseAccessAllocator.modify,run,ite_eq_right hz,hr] <;> omega

theorem unlink (state : State) (key : Nat) (range : Range) :
    (run (SparseAccessAllocator.unlink key range) state).2.2≤12 := by
  have hl := modify state range.previous (fun node => {node with following:=range.following})
  have hr := modify (run (SparseAccessAllocator.modify range.previous (fun node => {node with following:=range.following})) state).2.1
    range.following (fun node => {node with previous:=range.previous})
  simp only [SparseAccessAllocator.unlink,run_bind,run]
  by_cases hz : range.previous=0
  · simp only [ite_eq_left hz];omega
  · simp only [ite_eq_right hz];omega

theorem shift (state : State) (old new : Nat) (range : Range) :
    (run (SparseAccessAllocator.shift old new range) state).2.2≤13 := by
  have hl := modify state range.previous (fun node => {node with following:=new})
  have hr := modify (run (SparseAccessAllocator.modify range.previous (fun node => {node with following:=new})) state).2.1
    range.following (fun node => {node with previous:=new})
  simp only [SparseAccessAllocator.shift,run_bind,run]
  by_cases hz : range.previous=0
  · simp only [ite_eq_left hz];omega
  · simp only [ite_eq_right hz];omega

theorem allocate (state : State) : (run SparseAccessAllocator.allocate state).2.2≤20 := by
  by_cases hz : state.first=0
  · simp only [SparseAccessAllocator.allocate,run,ite_eq_left hz];omega
  · cases hr : state.ranges state.first with
    | none => simp only [SparseAccessAllocator.allocate,run,ite_eq_right hz,hr];omega
    | some range =>
      by_cases he : state.first=range.upper
      · have hc := unlink state state.first range
        simp only [SparseAccessAllocator.allocate,run,ite_eq_right hz,hr,ite_eq_left he,run_bind];omega
      · have hc := shift state state.first (state.first+1) range
        simp only [SparseAccessAllocator.allocate,run,ite_eq_right hz,hr,ite_eq_right he,run_bind];omega

theorem insertRange (state : State) (handle : Nat) :
    (run (SparseAccessAllocator.insertRange handle) state).2.2≤8 := by
  have hc := modify state state.first (fun range => {range with previous:=handle})
  simp only [SparseAccessAllocator.insertRange,run,run_bind];omega

theorem extend (state : State) (key upper : Nat) :
    (run (SparseAccessAllocator.extend key upper) state).2.2≤5 := by
  cases hr : state.ranges key <;> simp only [SparseAccessAllocator.extend,run,hr] <;> omega

theorem release (state : State) (handle : Nat) :
    (run (SparseAccessAllocator.release handle) state).2.2≤26 := by
  cases hl : state.live handle with
  | false => simp only [SparseAccessAllocator.release,run,hl,Bool.false_eq_true,ite_false];omega
  | true =>
    cases hleft : state.ends (handle-1) <;> cases hright : state.ranges (handle+1)
    · have hc := insertRange state handle
      simp only [SparseAccessAllocator.release,run,hl,ite_true,hleft,hright,run_bind];omega
    · rename_i range
      have hc := shift state (handle+1) handle range
      simp only [SparseAccessAllocator.release,run,hl,ite_true,hleft,hright,run_bind];omega
    · rename_i start
      have hc := extend state start handle
      simp only [SparseAccessAllocator.release,run,hl,ite_true,hleft,hright,run_bind];omega
    · rename_i start range
      have hu := unlink state (handle+1) range
      have he := extend (run (SparseAccessAllocator.unlink (handle+1) range) state).2.1 start range.upper
      simp only [SparseAccessAllocator.release,run,hl,ite_true,hleft,hright,run_bind];omega

theorem allocation_trace (state : State) : (SparseAccessTrace.trace SparseAccessAllocator.allocate state).length≤20 := by
  rw [SparseAccessTrace.length];exact allocate state

theorem release_trace (state : State) (handle : Nat) :
    (SparseAccessTrace.trace (SparseAccessAllocator.release handle) state).length≤26 := by
  rw [SparseAccessTrace.length];exact release state handle

end DynamicLexBFS.SparseAccessAllocatorCharge
