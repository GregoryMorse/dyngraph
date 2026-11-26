module
public import OrdinaryBFSDeletionScan

@[expose] public section

set_option autoImplicit false

/-! BFS:27–28. When repairing a shortest layer, every surviving arc
from a reachable distinct owner into the old subtree occurs in the
actual candidate row. The root filter loses no such arc. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionCandidateEdges
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSDeletionPrescan
open OrdinaryBFSDeletionScan ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

theorem root_has_no_entry (E : α → α → Bool) (r x y v : α) (old : State α)
    (valid : Valid E r old) (treeEdge : old.parent y = some x)
    (inside : Below old.parent y v) :
    Dynamic.update false E x y r v ≠ true := by
  intro arc
  have yNotRoot : y ≠ r := by
    intro root
    rw [root,valid.view.root_parent] at treeEdge
    cases treeEdge
  have absent := root_outside E r y old valid yNotRoot
  have notRoot : v ≠ r := fun root => absent (root ▸ inside)
  have original := ArxivBFSMonotonic.delete_included E x y r v arc
  have selected := root_edge_is_parent E r v old valid notRoot original
  cases inside with
  | start =>
    have same := Option.some.inj (treeEdge.symm.trans selected)
    subst x
    simp [Dynamic.update,Dynamic.changed] at arc
  | child prior relation =>
    have same := Option.some.inj (relation.symm.trans selected)
    exact absent (same ▸ prior)

theorem reached_owner_candidates (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (treeEdge : old.parent y = some x) (pred : α → List α)
    (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (out : Scan α) (ran : linkedScan old r tree sizes x y pred = some out)
    (p v : α) (reachable : Reachable (Dynamic.update false E x y) r p) :
    v ∈ out.candidates p ↔ Below old.parent y v ∧ p ≠ v ∧ Dynamic.update false E x y p v = true := by
  obtain ⟨actual,returned,spec,_,_,_⟩ :=
    linked_scan_correct E r x y old valid tree linked sizes counts treeEdge pred rows
  have same := Option.some.inj (returned.symm.trans ran)
  subst actual
  rw [spec]
  constructor
  · rintro ⟨inside,inRow,separate,_⟩
    exact ⟨inside,separate,(rows v p).1 inRow⟩
  · rintro ⟨inside,separate,arc⟩
    have pNotRoot : p ≠ r := by
      intro root
      subst p
      exact root_has_no_entry E r x y v old valid treeEdge inside arc
    have inOld := (valid.view.bfs.2.2.1 p).1 (ArxivBFSMonotonic.deletion_reach E r x y p reachable)
    obtain ⟨owner,_,_,chosen,_⟩ := valid.view.parents p inOld pNotRoot
    exact ⟨inside,(rows v p).2 arc,separate,by simp [chosen]⟩

end DynamicLexBFS.OrdinaryBFSDeletionCandidateEdges
