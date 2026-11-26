module
public import ChildrenBridge

@[expose] public section

/-! Instantiate the initial settled-parent view from actual stored fields.
Unsettled old suffix fields need not be cleared to obtain the prefix view.
This module concerns the indexed functional store; concrete tree sentinel
encoding and selective child edits require their own representation proofs. -/
namespace DynamicLexBFS.SelectiveParentView
open Completion
variable {α : Type} [DecidableEq α]

theorem first_outside (E : α → α → Bool) (r : α) (V order : List α)
    (ho : RootedOrder E r V order) (v : α) (hv : v ∉ order) :
    ParentState.first E r order v = none := by
  by_cases hr : v = r
  · simp [ParentState.first,hr]
  · simp only [ParentState.first,ite_eq_right hr]
    apply List.find?_eq_none.mpr
    intro p hp he
    exact hv ((ho.2.2.1 v).mp (.step ((ho.2.2.1 p).mpr hp) he))

theorem parent_total (E : α → α → Bool) (r : α) (V order : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V order state) :
    state.values.parent = ParentState.first E r order := by
  funext v
  by_cases hv : v ∈ order
  · exact ChildrenBridge.parent_field E r V order state hm v hv
  · rw [ChildrenBridge.parent_outside E r V order state hm v hv]
    exact (first_outside E r V order hm.core.core.rooted v hv).symm

theorem retain_actual (E : α → α → Bool) (r : α) (V pre post : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V (pre ++ post) state) :
    (fun v => ParentState.retain pre (state.values.parent v)) = ParentState.first E r pre := by
  rw [parent_total E r V (pre ++ post) state hm]
  funext v
  by_cases hv : v = r
  · simp [ParentState.first,ParentState.retain,hv]
  · simp only [ParentState.first,ite_eq_right hv]
    exact ParentState.retain_find (fun p => E p v) pre post

theorem seed_actual (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V pre post : List α) (state : AuxCore.State α) (hm : AuxCore.Model E r V (pre ++ post) state) :
    ParentState.seed (Dynamic.update ins E x y) r y pre state.values.parent =
      ParentState.first (Dynamic.update ins E x y) r pre :=
  ParentState.seed_correct ins E r x y pre post state.values.parent
    (parent_total E r V (pre ++ post) state hm)

def indexedRetain (position : PositionStore.Store α) (T : Nat) (parent : Option α) : Option α :=
  parent.bind (fun p => if PrefixVisited.prefixFlag position T p then some p else none)

theorem indexed_retain (position : PositionStore.Store α) (order : List α) (T : Nat)
    (hp : PrefixVisited.Positions position order) (hn : order.Nodup) (parent : Option α) :
    indexedRetain position T parent = ParentState.retain (order.take T) parent := by
  cases parent with
  | none => rfl
  | some p =>
    have hh := PrefixVisited.prefix_seen position order T hp hn p
    simp only [indexedRetain,ParentState.retain,Option.bind_some,hh]

theorem indexed_actual (E : α → α → Bool) (r : α) (V pre post : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V (pre ++ post) state) :
    (fun v => indexedRetain state.base.core.globalOrder.position pre.length (state.values.parent v)) =
      ParentState.first E r pre := by
  have hret := retain_actual E r V pre post state hm
  funext v
  rw [indexed_retain state.base.core.globalOrder.position (pre ++ post) pre.length
    hm.core.core.globalOrder.2.1 hm.core.core.rooted.2.1 (state.values.parent v),List.take_left]
  exact congrFun hret v

end DynamicLexBFS.SelectiveParentView
