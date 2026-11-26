module
public import SparseAccessAllocator
public import SparseMetadataWriteProgram

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.SparseAccessAllocatorResult
open SparseIntervalPool SparseAccessProgram

theorem modify (state : State) (key : Nat) (f : Range → Range) :
    (run (SparseAccessAllocator.modify key f) state).2.1=(SparseIntervalPool.modify state key f).1 := by
  by_cases hz : key=0
  · simp only [SparseAccessAllocator.modify,run,hz,ite_true,SparseIntervalPool.modify]
  · cases hr : state.ranges key <;>
      simp only [SparseAccessAllocator.modify,run,ite_eq_right hz,hr,SparseIntervalPool.modify,SparseMetadataWriteProgram.apply]

theorem modify_first (state : State) (key : Nat) (f : Range → Range) :
    (SparseIntervalPool.modify state key f).1.first=state.first := by
  by_cases hz : key=0
  · simp only [SparseIntervalPool.modify,ite_eq_left hz]
  · cases hr : state.ranges key <;> simp only [SparseIntervalPool.modify,ite_eq_right hz,hr]

theorem unlink (state : State) (key : Nat) (range : Range) :
    (run (SparseAccessAllocator.unlink key range) state).2.1=(SparseIntervalPool.unlink state key range).1 := by
  simp only [SparseAccessAllocator.unlink,run_bind,modify,modify_first,run]
  by_cases hz : range.previous=0
  · simp only [ite_eq_left hz,SparseMetadataWriteProgram.apply,SparseIntervalPool.unlink]
  · simp only [ite_eq_right hz,SparseMetadataWriteProgram.apply,SparseIntervalPool.unlink]

theorem shift (state : State) (old new : Nat) (range : Range) :
    (run (SparseAccessAllocator.shift old new range) state).2.1=(SparseIntervalPool.shift state old new range).1 := by
  simp only [SparseAccessAllocator.shift,run_bind,modify,modify_first,run]
  by_cases hz : range.previous=0
  · simp only [ite_eq_left hz,SparseMetadataWriteProgram.apply,SparseIntervalPool.shift]
  · simp only [ite_eq_right hz,SparseMetadataWriteProgram.apply,SparseIntervalPool.shift]

theorem allocate (state : State) :
    (run SparseAccessAllocator.allocate state).1=(SparseIntervalPool.allocate state).handle ∧
    (run SparseAccessAllocator.allocate state).2.1=(SparseIntervalPool.allocate state).state := by
  by_cases hz : state.first=0
  · simp only [SparseAccessAllocator.allocate,run,ite_eq_left hz,SparseMetadataWriteProgram.apply,
      SparseIntervalPool.allocate]
    exact ⟨True.intro,True.intro⟩
  · cases hr : state.ranges state.first with
    | none =>
      simp only [SparseAccessAllocator.allocate,run,ite_eq_right hz,hr,SparseIntervalPool.allocate]
      exact ⟨True.intro,True.intro⟩
    | some range =>
      by_cases he : state.first=range.upper
      · simp only [SparseAccessAllocator.allocate,run,ite_eq_right hz,hr,ite_eq_left he,run_bind,
          unlink,SparseMetadataWriteProgram.apply,SparseIntervalPool.allocate]
        exact ⟨True.intro,True.intro⟩
      · simp only [SparseAccessAllocator.allocate,run,ite_eq_right hz,hr,ite_eq_right he,run_bind,
          shift,SparseMetadataWriteProgram.apply,SparseIntervalPool.allocate]
        exact ⟨True.intro,True.intro⟩

theorem insertRange (state : State) (handle : Nat) :
    (run (SparseAccessAllocator.insertRange handle) state).2.1=(SparseIntervalPool.insertRange state handle).1 := by
  simp only [SparseAccessAllocator.insertRange,run,run_bind,modify,SparseMetadataWriteProgram.apply,SparseIntervalPool.insertRange]

theorem extend (state : State) (key upper : Nat) :
    (run (SparseAccessAllocator.extend key upper) state).2.1=(SparseIntervalPool.extend state key upper).1 := by
  cases hr : state.ranges key <;>
    simp only [SparseAccessAllocator.extend,run,hr,SparseMetadataWriteProgram.apply,SparseIntervalPool.extend]

theorem release (state : State) (handle : Nat) :
    (run (SparseAccessAllocator.release handle) state).2.1=(SparseIntervalPool.release state handle).1 := by
  cases hl : state.live handle with
  | false => simp only [SparseAccessAllocator.release,run,hl,Bool.false_eq_true,ite_false,SparseIntervalPool.release]
  | true =>
      cases hleft : state.ends (handle-1) <;> cases hright : state.ranges (handle+1) <;>
        simp only [SparseAccessAllocator.release,run,hl,ite_true,hleft,hright,run_bind,insertRange,extend,shift,unlink,
          SparseMetadataWriteProgram.apply,SparseIntervalPool.release]

end DynamicLexBFS.SparseAccessAllocatorResult
