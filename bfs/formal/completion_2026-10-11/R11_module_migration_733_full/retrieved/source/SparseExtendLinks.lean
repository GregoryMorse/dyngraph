module
public import SparseLiftFrames

@[expose] public section


set_option autoImplicit false

/-! Changing an upper endpoint preserves both intrusive link fields and
the represented list. This includes missing-record no-op execution. -/
namespace DynamicLexBFS.SparseExtendLinks
open SparseIntervalPool SparseLinkViews

theorem fields (state : State) (key upper : Nat) :
    next (extend state key upper).1=next state ∧ previous (extend state key upper).1=previous state := by
  cases hr : state.ranges key with
  | none =>
    simp only [extend,hr]
    exact ⟨True.intro,True.intro⟩
  | some range =>
    simp only [extend,hr]
    constructor
    · change field (set state.ranges key (some {range with upper:=upper})) Range.following=next state
      rw [field_set]
      have hv : next state key=range.following := by
        simp only [next,field,hr,Option.map_some,Option.getD_some]
      change set (next state) key range.following=next state
      rw [←hv,set_current]
    · change field (set state.ranges key (some {range with upper:=upper})) Range.previous=previous state
      rw [field_set]
      have hv : previous state key=range.previous := by
        simp only [previous,field,hr,Option.map_some,Option.getD_some]
      change set (previous state) key range.previous=previous state
      rw [←hv,set_current]

theorem head (state : State) (key upper : Nat) : (extend state key upper).1.first=state.first := by
  cases hr : state.ranges key <;> simp only [extend,hr]

theorem heap (state : State) (key upper tail : Nat) :
    SparseIntervalModel.lift (extend state key upper).1 tail=SparseIntervalModel.lift state tail := by
  have hf := fields state key upper
  rw [SparseLiftFrames.lift_frame,head,hf.1,hf.2,←SparseLiftFrames.lift_frame]

theorem links (state : State) (key upper : Nat) (starts : List Nat)
    (hm : SparseIntervalModel.Links state starts) :
    SparseIntervalModel.Links (extend state key upper).1 starts := by
  change IndexedLinks.Rep (SparseIntervalModel.lift (extend state key upper).1 (IndexedLinks.last 0 starts)) 0 _
  rw [heap]
  exact hm

end DynamicLexBFS.SparseExtendLinks
