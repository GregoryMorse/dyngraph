module
public import CircularTreeLevels

@[expose] public section

/-! Preparation executes the circular node/edge procedures and reads
real-root membership directly from the maintained root index. -/
namespace DynamicLexBFS.CircularTreePrepare
open CircularTree
variable {α : Type} [DecidableEq α]

def prepare (r : α) (state : State α) (v : α) : State α × Nat :=
  match state.parent v with
  | none =>
    let added := CircularTreeNodes.addNode r state v
    (added.1,added.2+2)
  | some p =>
    if p ≠ r ∨ rootEdge r state v = true then
      let removed := CircularTreeEdges.removeEdge r state p v
      (removed.1,removed.2+4)
    else (state,4)

theorem refines (r : α) (state : State α) (reference : VirtualTree.State α) (v : α)
    (hr : Related r state reference) (hm : VirtualTree.Model r reference) (hv : v ≠ r) :
    Related r (prepare r state v).1 (VirtualPrepare.prepare r reference v).1 ∧
      (prepare r state v).2 ≤ 4*(VirtualPrepare.prepare r reference v).2 := by
  cases hp : reference.parent v with
  | none =>
    have hmissing : reference.present v = false := by
      cases he : reference.present v with
      | false => rfl
      | true =>
        obtain ⟨p,hp'⟩ := hm.present_parent v hv he
        rw [hp] at hp'
        cases hp'
    have hc := CircularTreeNodes.add_refines r state reference v hr hm hmissing
    simp only [prepare,VirtualPrepare.prepare,hr.parent,hp]
    refine ⟨hc.1,?_⟩
    have hb := hc.2
    omega
  | some p =>
    by_cases he : p ≠ r ∨ reference.rootEdge v = true
    · have hreal : VirtualTree.parent r reference v = some p := by
        by_cases hpr : p = r
        · subst p
          have hf : reference.rootEdge v = true := he.resolve_left (by simp)
          exact (VirtualTree.raw_root r reference hm v).mpr hf
        · exact (VirtualTree.raw_nonroot r reference v p hpr).mpr hp
      have hc := CircularTreeEdges.remove_refines r state reference p v hr hreal
      simp only [prepare,VirtualPrepare.prepare,hr.parent,hp,root_edge_eq r state reference hr,ite_eq_left he]
      refine ⟨hc.1,?_⟩
      have hb := hc.2
      omega
    · simp only [prepare,VirtualPrepare.prepare,hr.parent,hp,root_edge_eq r state reference hr,ite_eq_right he]
      exact ⟨hr,by decide⟩

end DynamicLexBFS.CircularTreePrepare
