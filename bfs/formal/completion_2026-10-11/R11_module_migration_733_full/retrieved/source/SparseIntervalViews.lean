module
public import SparseIntervalPool

@[expose] public section


set_option autoImplicit false

/-! Interval geometry is separated from its intrusive list links. These
equalities describe the actual helper execution, including unchanged live
and capacity fields, so subsequent partition proofs need no output contract. -/
namespace DynamicLexBFS.SparseIntervalViews
open SparseIntervalPool

def uppers (state : State) : Nat → Option Nat :=
  fun key => (state.ranges key).map Range.upper

theorem map_set {α β : Type} (table : Nat → Option α) (key : Nat)
    (value : Option α) (f : α → β) :
    (fun other => (SparseIntervalPool.set table key value other).map f)=
      SparseIntervalPool.set (fun other => (table other).map f) key (value.map f) := by
  funext other
  by_cases he : other=key
  · simp only [SparseIntervalPool.set,ite_eq_left he]
  · simp only [SparseIntervalPool.set,ite_eq_right he]

theorem modify_view (state : State) (key : Nat) (f : Range → Range)
    (hf : ∀ range, (f range).upper=range.upper) :
    (modify state key f).1.capacity=state.capacity ∧
      (modify state key f).1.live=state.live ∧
      uppers (modify state key f).1=uppers state := by
  by_cases hz : key=0
  · simp only [SparseIntervalPool.modify,ite_eq_left hz]
    exact ⟨True.intro,True.intro,True.intro⟩
  · cases hr : state.ranges key with
    | none =>
      simp only [SparseIntervalPool.modify,ite_eq_right hz,hr]
      exact ⟨True.intro,True.intro,True.intro⟩
    | some range =>
      simp only [SparseIntervalPool.modify,ite_eq_right hz,hr]
      refine ⟨True.intro,True.intro,?_⟩
      change (fun other => (SparseIntervalPool.set state.ranges key (some (f range)) other).map
        Range.upper)=uppers state
      rw [map_set]
      funext other
      by_cases he : other=key
      · simp only [SparseIntervalPool.set,ite_eq_left he,Option.map_some]
        change some (f range).upper=(state.ranges other).map Range.upper
        rw [he,hr]
        exact congrArg some (hf range)
      · simp only [SparseIntervalPool.set,ite_eq_right he]
        rfl

theorem unlink_view (state : State) (key : Nat) (range : Range) :
    (unlink state key range).1.capacity=state.capacity ∧
      (unlink state key range).1.live=state.live ∧
      uppers (unlink state key range).1=SparseIntervalPool.set (uppers state) key none := by
  let left := modify state range.previous (fun node => {node with following:=range.following})
  let right := modify left.1 range.following (fun node => {node with previous:=range.previous})
  have hl := modify_view state range.previous
    (fun node => {node with following:=range.following}) (fun _ => rfl)
  have hr := modify_view left.1 range.following
    (fun node => {node with previous:=range.previous}) (fun _ => rfl)
  change right.1.capacity=state.capacity ∧ right.1.live=state.live ∧
    (fun other => (SparseIntervalPool.set right.1.ranges key none other).map Range.upper)=
      SparseIntervalPool.set (uppers state) key none
  refine ⟨hr.1.trans hl.1,hr.2.1.trans hl.2.1,?_⟩
  rw [map_set]
  change SparseIntervalPool.set (uppers right.1) key none=SparseIntervalPool.set (uppers state) key none
  rw [hr.2.2,hl.2.2]

theorem shift_view (state : State) (old new : Nat) (range : Range) :
    (shift state old new range).1.capacity=state.capacity ∧
      (shift state old new range).1.live=state.live ∧
      uppers (shift state old new range).1=
        SparseIntervalPool.set (SparseIntervalPool.set (uppers state) old none) new (some range.upper) := by
  let left := modify state range.previous (fun node => {node with following:=new})
  let right := modify left.1 range.following (fun node => {node with previous:=new})
  have hl := modify_view state range.previous (fun node => {node with following:=new}) (fun _ => rfl)
  have hr := modify_view left.1 range.following (fun node => {node with previous:=new}) (fun _ => rfl)
  change right.1.capacity=state.capacity ∧ right.1.live=state.live ∧
    (fun other => (SparseIntervalPool.set (SparseIntervalPool.set right.1.ranges old none)
      new (some range) other).map Range.upper)=
        SparseIntervalPool.set (SparseIntervalPool.set (uppers state) old none) new (some range.upper)
  refine ⟨hr.1.trans hl.1,hr.2.1.trans hl.2.1,?_⟩
  rw [map_set,map_set]
  change SparseIntervalPool.set (SparseIntervalPool.set (uppers right.1) old none) new (some range.upper)=_
  rw [hr.2.2,hl.2.2]

theorem insert_view (state : State) (handle : Nat) :
    (insertRange state handle).1.capacity=state.capacity ∧
      (insertRange state handle).1.live=state.live ∧
      uppers (insertRange state handle).1=SparseIntervalPool.set (uppers state) handle (some handle) := by
  let patched := modify state state.first (fun range => {range with previous:=handle})
  have hp := modify_view state state.first (fun range => {range with previous:=handle}) (fun _ => rfl)
  change patched.1.capacity=state.capacity ∧ patched.1.live=state.live ∧
    (fun other => (SparseIntervalPool.set patched.1.ranges handle
      (some ⟨handle,0,state.first⟩) other).map Range.upper)=
        SparseIntervalPool.set (uppers state) handle (some handle)
  refine ⟨hp.1,hp.2.1,?_⟩
  rw [map_set]
  change SparseIntervalPool.set (uppers patched.1) handle (some handle)=_
  rw [hp.2.2]

theorem extend_view (state : State) (key upper : Nat) :
    (extend state key upper).1.capacity=state.capacity ∧
      (extend state key upper).1.live=state.live ∧
      uppers (extend state key upper).1=
        match state.ranges key with
        | none => uppers state
        | some _ => SparseIntervalPool.set (uppers state) key (some upper) := by
  cases hr : state.ranges key with
  | none =>
    simp only [extend,hr]
    exact ⟨True.intro,True.intro,True.intro⟩
  | some range =>
    simp only [extend,hr]
    refine ⟨True.intro,True.intro,?_⟩
    change (fun other => (SparseIntervalPool.set state.ranges key
      (some {range with upper:=upper}) other).map Range.upper)=
        SparseIntervalPool.set (uppers state) key (some upper)
    rw [map_set]
    rfl

end DynamicLexBFS.SparseIntervalViews
