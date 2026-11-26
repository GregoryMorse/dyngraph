module
public import OrdinaryBFSCountedRowFrame
public import OrdinaryBFSRowCounts

@[expose] public section

set_option autoImplicit false

/-! BFS:14,18–20. The root-only linked certificate is the seed. A fresh
vertex becomes the last real child of its already discovered parent,
with the parent and level fields written by the indexed tree operation. -/
namespace DynamicLexBFS.OrdinaryBFSLinkedInitStep
open OrdinaryBFSCountedRowFrame OrdinaryBFSPostTailRows OrdinaryBFSParentLoop OrdinaryBFSRowCounts
open VirtualOrderedEdges OwnedChildOrder
variable {α : Type} [DecidableEq α]

def rootTree (r : α) : VirtualTree.State α :=
  ⟨fun _ => none,fun v => if v = r then some 0 else none,fun v => decide (v = r),
    fun _ => false,OwnedChildLists.empty,OwnedChildLists.empty⟩

theorem root_model (r : α) : VirtualTree.Model r (rootTree r) := by
  refine ⟨by simp [rootTree],rfl,by simp [rootTree],?_,?_,?_,?_,?_,?_⟩
  · intro v p edge
    cases edge
  · intro v away present
    simp [rootTree,away] at present
  · intro v
    by_cases same : v = r <;> simp [rootTree,same]
  · intro v flagged
    cases flagged
  · exact OwnedChildFamily.empty_model
  · have parents : VirtualTree.rootParents r (rootTree r).rootEdge = (fun _ => none) := by
      funext v
      simp [VirtualTree.rootParents,rootTree]
    rw [parents]
    exact OwnedChildFamily.empty_model

theorem root_rows (r : α) (p : α) : ChildRow r (rootTree r) p [] := by
  let rows : Rows α := ⟨fun _ => [],fun _ => []⟩
  have represented : Represented (rootTree r) rows := ⟨OwnedChildLists.empty_model,OwnedChildLists.empty_model⟩
  have output := write_rows r (rootTree r) (root_model r) rows represented p
  simpa [rows,Rows.real] using output

theorem fresh_append_rows (r : α) (t : VirtualTree.State α) (p v : α)
    (model : VirtualTree.Model r t) (rows : α → List α) (stored : ∀ q, ChildRow r t q (rows q))
    (fresh : t.present v = false) (away : v ≠ r) (apart : p ≠ v) (owner : t.present p = true) :
    ∀ q, ChildRow r (VirtualReparent.reparent r t p v).1 q
      (if q = p then rows q ++ [v] else rows q) := by
  obtain ⟨frame,rep,visible⟩ := read_frame r t model rows stored
  have birth := VirtualOrderedEdges.add_node r t frame v model rep fresh
  have oldRaw := VirtualTree.absent_parent r t model v fresh
  have prepared : (VirtualPrepare.prepare r t v).1 = (VirtualNodes.addNode r t v).1 := by
    simp [VirtualPrepare.prepare,oldRaw]
  have arrange := (VirtualPrepare.correct_cost r t v model away).1
  have attached := VirtualOrderedEdges.add_edge r (VirtualPrepare.prepare r t v).1 (frame.birth r v) p v
    arrange.valid (prepared.symm ▸ birth) arrange.raw arrange.dummy
  have result := (VirtualReparent.reparent_correct_cost r t p v model away apart owner).1
  let updated := (frame.birth r v).attach r p v
  have associated : Represented (VirtualReparent.reparent r t p v).1 updated :=
    ⟨attached.direct,attached.rootIndex⟩
  intro q
  have row := write_rows r (VirtualReparent.reparent r t p v).1 result updated associated q
  have eq : updated.real r q = if q = p then rows q ++ [v] else rows q := by
    dsimp [updated]
    rw [attach_real,birth_real,visible]
    by_cases same : q = p
    · subst q
      simp [appendAt,OwnedChildLists.writeRow]
    · simp [appendAt,OwnedChildLists.writeRow,same]
  rwa [eq] at row

end DynamicLexBFS.OrdinaryBFSLinkedInitStep
