module
public import SparseNameRelease

@[expose] public section


set_option autoImplicit false

/-! Resolve is a proof-side interpretation of logical pointers, not a
runtime name dictionary. Null stays null. Extending the name annotation
preserves older references; an allocated address remains bounded by
actual allocator capacity. These facts support local pointer simulation. -/
namespace DynamicLexBFS.SparseNameResolve
open SparseNameBindings

def resolve (state : State) (logical : Nat) : Nat := (state.forward logical).getD 0

theorem zero_absent (state : State) (live starts : List Nat) (hm : Model state live starts) :
    state.forward 0=none := by
  cases hr : state.forward 0 with
  | none => rfl
  | some physical =>
    have hb := hm.logicalBounds 0 physical hr
    omega

theorem resolve_zero (state : State) (live starts : List Nat) (hm : Model state live starts) :
    resolve state 0=0 := by
  rw [resolve,zero_absent state live starts hm]
  rfl

theorem bound (state : State) (live starts : List Nat) (hm : Model state live starts) (logical : Nat) :
    resolve state logical≤state.pool.capacity := by
  cases hr : state.forward logical with
  | none =>
    simp only [resolve,hr,Option.getD_none]
    exact Nat.zero_le _
  | some physical =>
    simp only [resolve,hr,Option.getD_some]
    exact (SparseNameRelease.physical_bounds state live starts hm logical physical hr).2

theorem injective_at (state : State) (live starts : List Nat) (hm : Model state live starts)
    (first second physical : Nat) (hf : state.forward first=some physical)
    (hs : state.forward second=some physical) : first=second := by
  have hfirst := (hm.inverse first physical).mp hf
  have hsecond := (hm.inverse second physical).mp hs
  exact Option.some.inj (hfirst.symm.trans hsecond)

theorem reserve_old (state : State) (logical : Nat) (hb : logical<state.next) :
    resolve (reserve state).1 logical=resolve state logical := by
  have he : logical≠state.next := by omega
  simp only [resolve,reserve,SparseIntervalPool.set,ite_eq_right he]

theorem reserve_twice_old (state : State) (logical : Nat) (hb : logical<state.next) :
    resolve (reserve (reserve state).1).1 logical=resolve state logical := by
  have hnext : logical<(reserve state).1.next := by
    change logical<state.next+1
    omega
  rw [reserve_old _ logical hnext,reserve_old state logical hb]

theorem release_other (state : State) (physical erased logical : Nat)
    (hr : state.reverse physical=some erased) (he : logical≠erased) :
    resolve (release state physical) logical=resolve state logical := by
  simp only [resolve,release,hr,SparseIntervalPool.set,ite_eq_right he]

end DynamicLexBFS.SparseNameResolve
