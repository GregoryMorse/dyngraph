module
public import SparseIntervalViews

@[expose] public section


set_option autoImplicit false

/-! Exact link-field projections of the pool's node edits. These lemmas
support the intrusive-list preservation proof against IndexedLinks. -/
namespace DynamicLexBFS.SparseLinkViews
open SparseIntervalPool

def field (nodes : Nat → Option Range) (read : Range → Nat) : Nat → Nat :=
  fun key => ((nodes key).map read).getD 0

def next (state : State) : Nat → Nat := field state.ranges Range.following
def previous (state : State) : Nat → Nat := field state.ranges Range.previous

theorem field_set (nodes : Nat → Option Range) (key : Nat) (value : Option Range)
    (read : Range → Nat) : field (SparseIntervalPool.set nodes key value) read=
      SparseIntervalPool.set (field nodes read) key ((value.map read).getD 0) := by
  funext other
  by_cases he : other=key
  · simp only [field,SparseIntervalPool.set,ite_eq_left he]
  · simp only [field,SparseIntervalPool.set,ite_eq_right he]

theorem set_current {α : Type} (table : Nat → α) (key : Nat) :
    SparseIntervalPool.set table key (table key)=table := by
  funext other
  by_cases he : other=key
  · rw [SparseIntervalPool.set,ite_eq_left he]
    exact (congrArg table he).symm
  · simp only [SparseIntervalPool.set,ite_eq_right he]

theorem modify_present (state : State) (key : Nat) (range : Range) (f : Range → Range)
    (hz : key≠0) (hr : state.ranges key=some range) :
    (SparseIntervalPool.modify state key f).1=
      {state with ranges:=SparseIntervalPool.set state.ranges key (some (f range))} := by
  simp only [SparseIntervalPool.modify,ite_eq_right hz,hr]

theorem modify_next (state : State) (key value : Nat) (range : Range)
    (hz : key≠0) (hr : state.ranges key=some range) :
    next (SparseIntervalPool.modify state key (fun node => {node with following:=value})).1=
        SparseIntervalPool.set (next state) key value ∧
      previous (SparseIntervalPool.modify state key (fun node => {node with following:=value})).1=
        previous state := by
  rw [modify_present state key range _ hz hr]
  constructor
  · change field (SparseIntervalPool.set state.ranges key (some {range with following:=value}))
      Range.following=SparseIntervalPool.set (next state) key value
    rw [field_set]
    rfl
  · change field (SparseIntervalPool.set state.ranges key (some {range with following:=value}))
      Range.previous=previous state
    rw [field_set]
    have hv : previous state key=range.previous := by
      simp only [previous,field,hr,Option.map_some,Option.getD_some]
    change SparseIntervalPool.set (previous state) key range.previous=previous state
    rw [←hv,set_current]

theorem modify_previous (state : State) (key value : Nat) (range : Range)
    (hz : key≠0) (hr : state.ranges key=some range) :
    previous (SparseIntervalPool.modify state key (fun node => {node with previous:=value})).1=
        SparseIntervalPool.set (previous state) key value ∧
      next (SparseIntervalPool.modify state key (fun node => {node with previous:=value})).1=
        next state := by
  rw [modify_present state key range _ hz hr]
  constructor
  · change field (SparseIntervalPool.set state.ranges key (some {range with previous:=value}))
      Range.previous=SparseIntervalPool.set (previous state) key value
    rw [field_set]
    rfl
  · change field (SparseIntervalPool.set state.ranges key (some {range with previous:=value}))
      Range.following=next state
    rw [field_set]
    have hv : next state key=range.following := by
      simp only [next,field,hr,Option.map_some,Option.getD_some]
    change SparseIntervalPool.set (next state) key range.following=next state
    rw [←hv,set_current]

end DynamicLexBFS.SparseLinkViews
