module
public import OrdinaryBFSDeletionAdvance

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The retained prefix already stores the earliest updated
parents before any repair window executes. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionRepeatEntry
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionFirstWindow
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionAdvance ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

theorem prefix_parents_at_cut (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (pred : α → List α) (start : Active α) (facts : FirstFacts r x y old pred start)
    (cut : old.parent y = some x) :
    PrefixParents (Dynamic.update false E x y) r (initialBody start) (old.order.take start.window.last) := by
  let done := old.order.take start.window.last
  have rank (a : α) (mem : a ∈ done) : old.order.idxOf a = done.idxOf a := by
    calc
      old.order.idxOf a = (done ++ old.order.drop start.window.last).idxOf a :=
        congrArg (List.idxOf a) (List.take_append_drop start.window.last old.order).symm
      _ = done.idxOf a := by rw [List.idxOf_append,ite_eq_left mem]
  have metric := prefix_window E r x y old valid pred start facts
  intro v mem
  have inside := (metric v).1 mem
  have away : v ≠ y := by
    intro eq
    have below : Below old.parent y v := eq.symm ▸ Below.start
    have late := subtree_depth E r x y v old valid cut below
    omega
  have stored : VirtualTree.parent r (initialBody start).tree v = old.parent v :=
    (facts.parents v).trans (ite_eq_right away)
  by_cases root : v = r
  · rw [ite_eq_left root,stored,root,valid.view.root_parent]
  · rw [ite_eq_right root]
    obtain ⟨p,pOld,pArc,pChosen,earlier⟩ := valid.view.parents v inside.1 root
    have pMem := (metric p).2 ⟨pOld,by omega⟩
    refine ⟨p,stored.trans pChosen,pMem,?_,?_⟩
    · exact (ArxivBFSNonTreeDeletion.delete_edge_preserved E x y p v (fun removed => away removed.2)).trans pArc
    · intro q qMem qArc
      have qOld := (metric q).1 qMem
      have earlier := earliest_le E r old.order v p q valid.view.bfs.2.1 root
        (valid.earliest ▸ pChosen) qOld.1 (ArxivBFSMonotonic.delete_included E x y _ _ qArc)
      rwa [rank p pMem,rank q qMem] at earlier

end DynamicLexBFS.OrdinaryBFSDeletionRepeatEntry
