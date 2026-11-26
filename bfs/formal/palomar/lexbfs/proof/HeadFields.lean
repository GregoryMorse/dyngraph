module
public import DeletionPrefixScan

@[expose] public section

/-! Selective changed-head operations on logical parent and level fields.
Only the changed head may be written; old suffix fields are retained.
Tree-link and virtual-root encodings are accounted for in a separate layer. -/
namespace DynamicLexBFS.HeadFields
open Completion SelectiveParentView
variable {α : Type} [DecidableEq α]

def view (position : PositionStore.Store α) (T : Nat) (fields : AuxFields.State α) : α → Option α :=
  fun v => indexedRetain position T (fields.parent v)

def putParent (fields : AuxFields.State α) (v : α) (parent : Option α) : AuxFields.State α :=
  ⟨fun w => if w = v then parent else fields.parent w,fields.level⟩

def insert (state : AuxCore.State α) (x y : α) : AuxFields.State α × Nat :=
  let T := (state.base.core.globalOrder.position x).getD 0
  if indexedRetain state.base.core.globalOrder.position T (state.values.parent y) = none then
    (AuxFields.put state.values y (some x) (some ((state.values.level x).getD 0+1)),12)
  else (state.values,6)

def delete (state : AuxCore.State α) (x y : α) (neighbors : List α) : AuxFields.State α × Nat :=
  let T := (state.base.core.globalOrder.position x).getD 0
  if state.values.parent y = some x then
    let detached := putParent state.values y none
    let found := DeletionPrefixScan.scan state.base.core.globalOrder.position T y neighbors none
    match found.1 with
    | none => (detached,found.2+5)
    | some p => (AuxFields.put detached y (some p) (some ((detached.level p).getD 0+1)),found.2+10)
  else (state.values,3)

theorem root_in_cut (E : α → α → Bool) (r x : α) (V pre post : List α)
    (ho : RootedOrder E r V (pre ++ x :: post)) : r ∈ pre ++ [x] := by
  cases pre with
  | nil =>
    have hx : x = r := Option.some.inj ho.1
    simp [hx]
  | cons v vs =>
    have hv : v = r := Option.some.inj ho.1
    simp [hv]

theorem pivot_flag (E : α → α → Bool) (r x : α) (V pre post : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) :
    PrefixVisited.prefixFlag state.base.core.globalOrder.position (pre.length+1) x = true := by
  have hp := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.globalOrder
  simp [PrefixVisited.prefixFlag,hp]

theorem old_view (E : α → α → Bool) (r x : α) (V pre post : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) :
    view state.base.core.globalOrder.position (pre.length+1) state.values = ParentState.first E r (pre ++ [x]) := by
  have hold : AuxCore.Model E r V ((pre ++ [x]) ++ post) state := by
    simpa only [List.append_assoc,List.singleton_append] using hm
  change (fun v => indexedRetain state.base.core.globalOrder.position (pre.length+1) (state.values.parent v)) = _
  simpa only [List.length_append,List.length_singleton] using
    indexed_actual E r V (pre ++ [x]) post state hold

theorem retained_pivot (position : PositionStore.Store α) (T : Nat) (x : α) (parent : Option α)
    (hx : PrefixVisited.prefixFlag position T x = true) :
    indexedRetain position T parent = some x ↔ parent = some x := by
  cases parent with
  | none => simp [indexedRetain]
  | some p =>
    by_cases hp : p = x
    · subst p; simp [indexedRetain,hx]
    · by_cases hf : PrefixVisited.prefixFlag position T p = true <;> simp [indexedRetain,hf,hp]

theorem view_changed (ins : Bool) (E : α → α → Bool) (r x y : α) (kept : List α)
    (position : PositionStore.Store α) (T : Nat) (old new : AuxFields.State α)
    (ho : view position T old = ParentState.first E r kept)
    (hy : view position T new y = ParentState.first (Dynamic.update ins E x y) r kept y)
    (hf : ∀ v, v ≠ y → new.parent v = old.parent v) :
    view position T new = ParentState.first (Dynamic.update ins E x y) r kept := by
  funext v
  by_cases hv : v = y
  · simpa only [hv] using hy
  · have hh : view position T new v = view position T old v := by simp only [view,hf v hv]
    rw [hh,ho]
    simp only [ParentState.first,ParentState.unchanged_head ins E x y v hv]

theorem insert_frame (state : AuxCore.State α) (x y v : α) (hv : v ≠ y) :
    (insert state x y).1.parent v = state.values.parent v ∧
      (insert state x y).1.level v = state.values.level v := by
  by_cases hc : indexedRetain state.base.core.globalOrder.position
      ((state.base.core.globalOrder.position x).getD 0) (state.values.parent y) = none
  · simp [insert,hc,AuxFields.put,hv]
  · simp [insert,hc]

theorem delete_frame (state : AuxCore.State α) (x y v : α) (neighbors : List α) (hv : v ≠ y) :
    (delete state x y neighbors).1.parent v = state.values.parent v ∧
      (delete state x y neighbors).1.level v = state.values.level v := by
  by_cases hc : state.values.parent y = some x
  · cases hf : (DeletionPrefixScan.scan state.base.core.globalOrder.position
        ((state.base.core.globalOrder.position x).getD 0) y neighbors none).1 with
    | none => simp [delete,hc,hf,putParent,hv]
    | some p => simp [delete,hc,hf,AuxFields.put,putParent,hv]
  · simp [delete,hc]

end DynamicLexBFS.HeadFields
