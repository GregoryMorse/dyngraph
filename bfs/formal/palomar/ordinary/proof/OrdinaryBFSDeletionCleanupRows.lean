module
public import OrdinaryBFSCountedRowFrame
public import VirtualCleanupStep

@[expose] public section

set_option autoImplicit false

/-! BFS:29. The physical linked-row effect of erasing a dead leaf is
exactly removal of that vertex from its one real parent's row. Its
temporary dummy root attachment is invisible to the real child rows. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionCleanupRows
open OrdinaryBFSParentLoop OrdinaryBFSCountedRowFrame OrdinaryBFSPostTailRows
open VirtualOrderedEdges OwnedChildOrder OwnedChildOwners
variable {α : Type} [DecidableEq α]

theorem prepare_leaf_rows (r : α) (s : VirtualTree.State α) (rows : Rows α) (v : α)
    (model : VirtualTree.Model r s) (represented : Represented s rows)
    (present : s.present v = true) (away : v ≠ r) :
    ∃ after, Represented (VirtualPrepare.prepare r s v).1 after ∧
      ∀ p, after.real r p = if VirtualTree.parent r s v = some p then (rows.real r p).erase v else rows.real r p := by
  obtain ⟨p,raw⟩ := model.present_parent v away present
  by_cases real : p ≠ r ∨ s.rootEdge v = true
  · have edge : VirtualTree.parent r s v = some p := by
      rcases real with outside | flag
      · simp [VirtualTree.parent,raw,outside]
      · by_cases root : p = r <;> simp [VirtualTree.parent,raw,root,flag]
    refine ⟨rows.detach r p v,?_,?_⟩
    · simpa [VirtualPrepare.prepare,raw,real] using
        VirtualOrderedEdges.remove_edge r s rows p v model represented edge
    · intro q
      rw [detach_real,edge]
      by_cases same : q = p
      · subst q
        simp [eraseAt,OwnedChildLists.writeRow]
      · simp [eraseAt,OwnedChildLists.writeRow,same,Ne.symm same]
  · have root : p = r := Classical.byContradiction (fun ne => real (.inl ne))
    have flag : s.rootEdge v = false := Bool.eq_false_iff.mpr (fun yes => real (.inr yes))
    have none : VirtualTree.parent r s v = none := by simp [VirtualTree.parent,raw,root,flag]
    refine ⟨rows,by simpa [VirtualPrepare.prepare,raw,real] using represented,?_⟩
    intro q
    simp [none]

theorem release_dummy_rows (r : α) (s : VirtualTree.State α) (rows : Rows α) (v : α)
    (model : VirtualTree.Model r s) (represented : Represented s rows) (raw : s.parent v = some r) :
    ∃ final, Represented (VirtualNodeRemoval.removeNode r s v).1 final ∧ final.real r = rows.real r := by
  have listed := (owners s.children rows.direct s.parent represented.direct model.children r v).2 raw
  obtain ⟨pre,post,shape⟩ := List.append_of_mem listed
  let final : Rows α := ⟨OwnedChildLists.writeRow rows.direct r (pre ++ post),rows.rootIndex⟩
  have cut := (OwnedChildRelease.correct_cost s.children rows.direct r v pre post represented.direct shape).1
  refine ⟨final,⟨cut,represented.rootIndex⟩,?_⟩
  funext p
  by_cases root : p = r <;> simp [final,Rows.real,OwnedChildLists.writeRow,root]

theorem erased_child_rows (r : α) (s : VirtualTree.State α) (v : α) (before : α → List α)
    (model : VirtualTree.Model r s) (rows : ∀ p, ChildRow r s p (before p))
    (present : s.present v = true) (away : v ≠ r) (leaf : ∀ w, s.parent w ≠ some v) :
    ∀ p, ChildRow r (VirtualCleanupStep.erase r s v).1 p
      (if VirtualTree.parent r s v = some p then (before p).erase v else before p) := by
  obtain ⟨frame,representation,view⟩ := read_frame r s model before rows
  obtain ⟨prepared,preRepresentation,preView⟩ := prepare_leaf_rows r s frame v model representation present away
  have pre := (VirtualPrepare.correct_cost r s v model away).1
  obtain ⟨final,finalRep,visible⟩ := release_dummy_rows r (VirtualPrepare.prepare r s v).1 prepared v
    pre.valid preRepresentation pre.raw
  have result := (VirtualCleanupStep.correct_cost r s v model away leaf).1
  intro p
  have row := write_rows r (VirtualCleanupStep.erase r s v).1 result.valid final finalRep p
  rw [visible,preView,view] at row
  exact row

end DynamicLexBFS.OrdinaryBFSDeletionCleanupRows
