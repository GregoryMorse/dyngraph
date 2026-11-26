module
public import VirtualTreeFacts

@[expose] public section

/-! Ordinary delayed-depth tree edge edits, including the two physical
occurrence orders. Root edits change only the separate real-root list;
non-root edits move the virtual occurrence and update its raw parent. -/
namespace DynamicLexBFS.VirtualEdges
open VirtualTree VirtualTreeFacts VirtualParentWrites OwnedChildOwners
variable {α : Type} [DecidableEq α]

def removeEdge (r : α) (state : State α) (p v : α) : State α × Nat :=
  if p = r then
    let cut := OwnedChildRelease.remove state.roots r v
    ({state with rootEdge := writeFlag state.rootEdge v false,roots := cut.1},cut.2+2)
  else
    let moved := OwnedChildMove.appendRemove state.children p r v
    ({state with parent := writeParent state.parent v (some r),children := moved.1},moved.2+2)

def addEdge (r : α) (state : State α) (p v : α) : State α × Nat :=
  if p = r then
    let added := OwnedChildLists.append state.roots r v
    ({state with rootEdge := writeFlag state.rootEdge v true,roots := added.1},added.2+2)
  else
    let moved := OwnedChildMove.removeAppend state.children r p v
    ({state with parent := writeParent state.parent v (some p),children := moved.1},moved.2+2)

theorem remove_correct_cost (r : α) (state : State α) (p v : α) (hm : Model r state)
    (hp : parent r state v = some p) :
    Model r (removeEdge r state p v).1 ∧
      parent r (removeEdge r state p v).1 = writeParent (parent r state) v none ∧
      (removeEdge r state p v).1.level = state.level ∧
      (removeEdge r state p v).1.present = state.present ∧
      (removeEdge r state p v).2 ≤ 13 := by
  have hraw := (parent_some_raw r state v p hp).1
  have hvr := raw_child_ne_root r state hm v p hraw
  by_cases hpr : p = r
  · subst p
    have hflag := (parent_some_raw r state v r hp).2 rfl
    have hRootParent : rootParents r state.rootEdge v = some r := by simp [rootParents,hflag]
    have hc := OwnedChildFamily.remove_correct_cost state.roots (rootParents r state.rootEdge) r v hm.roots hRootParent
    have hroots : OwnedChildFamily.Model (OwnedChildRelease.remove state.roots r v).1
        (rootParents r (writeFlag state.rootEdge v false)) := by
      simpa only [root_parents_write,Bool.false_eq_true,ite_false] using hc.1
    simp only [removeEdge,ite_true]
    refine ⟨root_flag_model r state v false _ hm hraw hroots,?_,trivial,trivial,?_⟩
    · simpa only [Bool.false_eq_true,ite_false] using root_flag_view r state v false _ hraw
    · rw [hc.2]
      decide
  · have hflag := nonroot_flag r state hm v p hraw hpr
    have hc := OwnedChildFamily.append_remove_correct_cost state.children state.parent p r v hm.children hraw hpr
    simp only [removeEdge,ite_eq_right hpr]
    refine ⟨reparent_model r state v r _ hm hvr (hm.parent_present v p hraw).1 hm.root_present hflag hc.1,?_,trivial,trivial,?_⟩
    · simpa only [ite_true] using reparent_view r state v r _ hflag
    · rw [hc.2]
      decide

theorem remove_dummy (r : α) (state : State α) (p v : α) (hm : Model r state)
    (hp : parent r state v = some p) :
    (removeEdge r state p v).1.parent v = some r ∧ (removeEdge r state p v).1.rootEdge v = false := by
  have hc := remove_correct_cost r state p v hm hp
  have hraw := (parent_some_raw r state v p hp).1
  have hvr := raw_child_ne_root r state hm v p hraw
  have hv : (removeEdge r state p v).1.present v = true := by
    rw [hc.2.2.2.1]
    exact (hm.parent_present v p hraw).1
  apply none_dummy r (removeEdge r state p v).1 hc.1 v hvr hv
  rw [hc.2.1]
  simp [writeParent]

theorem add_correct_cost (r : α) (state : State α) (p v : α) (hm : Model r state)
    (hp : state.parent v = some r) (hf : state.rootEdge v = false) (hactive : state.present p = true) :
    Model r (addEdge r state p v).1 ∧
      parent r (addEdge r state p v).1 = writeParent (parent r state) v (some p) ∧
      (addEdge r state p v).1.level = state.level ∧
      (addEdge r state p v).1.present = state.present ∧
      (addEdge r state p v).2 ≤ 13 := by
  have hvr := raw_child_ne_root r state hm v r hp
  by_cases hpr : p = r
  · subst p
    have hRootParent : rootParents r state.rootEdge v = none := by simp [rootParents,hf]
    have hc := OwnedChildFamily.append_correct_cost state.roots (rootParents r state.rootEdge) r v hm.roots hRootParent
    have hroots : OwnedChildFamily.Model (OwnedChildLists.append state.roots r v).1
        (rootParents r (writeFlag state.rootEdge v true)) := by
      simpa only [root_parents_write,ite_true] using hc.1
    simp only [addEdge,ite_true]
    refine ⟨root_flag_model r state v true _ hm hp hroots,?_,trivial,trivial,?_⟩
    · simpa only [ite_true] using root_flag_view r state v true _ hp
    · rw [hc.2]
      decide
  · have hc := OwnedChildFamily.remove_append_correct_cost state.children state.parent r p v hm.children hp (Ne.symm hpr)
    simp only [addEdge,ite_eq_right hpr]
    refine ⟨reparent_model r state v p _ hm hvr (hm.parent_present v r hp).1 hactive hf hc.1,?_,trivial,trivial,?_⟩
    · simpa only [ite_eq_right hpr] using reparent_view r state v p _ hf
    · rw [hc.2]
      decide

end DynamicLexBFS.VirtualEdges
