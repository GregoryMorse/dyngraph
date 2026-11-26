module
public import VirtualReparent
public import OwnedChildOrder

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24. Separate physical dummy attachments from real root
children, and project the existing indexed tree edits to exact sibling
rows. The row lists here are specifications of the links. -/
namespace DynamicLexBFS.VirtualOrderedEdges
open OwnedChildOrder VirtualTree
variable {α : Type} [DecidableEq α]

structure Rows (α : Type) where
  direct : α → List α
  rootIndex : α → List α

structure Represented (s : State α) (rows : Rows α) : Prop where
  direct : OwnedChildLists.Model s.children rows.direct
  rootIndex : OwnedChildLists.Model s.roots rows.rootIndex

def Rows.real (r : α) (rows : Rows α) (p : α) : List α :=
  if p = r then rows.rootIndex p else rows.direct p

def Rows.detach (r : α) (rows : Rows α) (p v : α) : Rows α :=
  if p = r then {rows with rootIndex := eraseAt rows.rootIndex r v}
  else {rows with direct := eraseAt (appendAt rows.direct r v) p v}

def Rows.attach (r : α) (rows : Rows α) (p v : α) : Rows α :=
  if p = r then {rows with rootIndex := appendAt rows.rootIndex r v}
  else {rows with direct := appendAt (eraseAt rows.direct r v) p v}

def Rows.birth (r : α) (rows : Rows α) (v : α) : Rows α :=
  {rows with direct := appendAt rows.direct r v}

theorem detach_real (r : α) (rows : Rows α) (p v : α) :
    (rows.detach r p v).real r = eraseAt (rows.real r) p v := by
  funext q
  by_cases hp : p = r
  · subst p
    by_cases hq : q = r <;> simp [Rows.detach,Rows.real,eraseAt,OwnedChildLists.writeRow,hq]
  · by_cases hq : q = r <;>
      simp [Rows.detach,Rows.real,eraseAt,appendAt,OwnedChildLists.writeRow,hp,hq,Ne.symm hp]

theorem attach_real (r : α) (rows : Rows α) (p v : α) :
    (rows.attach r p v).real r = appendAt (rows.real r) p v := by
  funext q
  by_cases hp : p = r
  · subst p
    by_cases hq : q = r <;> simp [Rows.attach,Rows.real,appendAt,OwnedChildLists.writeRow,hq]
  · by_cases hq : q = r <;>
      simp [Rows.attach,Rows.real,eraseAt,appendAt,OwnedChildLists.writeRow,hp,hq,Ne.symm hp]

theorem birth_real (r : α) (rows : Rows α) (v : α) : (rows.birth r v).real r = rows.real r := by
  funext p
  by_cases root : p = r <;> simp [Rows.birth,Rows.real,appendAt,OwnedChildLists.writeRow,root]

theorem remove_edge (r : α) (s : State α) (rows : Rows α) (p v : α)
    (model : Model r s) (rep : Represented s rows) (edge : parent r s v = some p) :
    Represented (VirtualEdges.removeEdge r s p v).1 (rows.detach r p v) := by
  have raw := (parent_some_raw r s v p edge).1
  by_cases root : p = r
  · subst p
    have flag := (parent_some_raw r s v r edge).2 rfl
    have listed : v ∈ rows.rootIndex r := (owners s.roots rows.rootIndex _ rep.rootIndex model.roots r v).mpr
      (by simp [rootParents,flag])
    simp only [VirtualEdges.removeEdge,Rows.detach,ite_true]
    exact ⟨rep.direct,remove_row s.roots rows.rootIndex r v rep.rootIndex listed⟩
  · have owned := owners s.children rows.direct _ rep.direct model.children
    have listed := (owned p v).mpr raw
    have fresh : v ∉ rows.direct r := fun mem => root (Option.some.inj (raw.symm.trans ((owned r v).mp mem)))
    simp only [VirtualEdges.removeEdge,Rows.detach,ite_eq_right root]
    exact ⟨move_append_remove s.children rows.direct p r v rep.direct root listed fresh,rep.rootIndex⟩

theorem add_edge (r : α) (s : State α) (rows : Rows α) (p v : α)
    (model : Model r s) (rep : Represented s rows) (raw : s.parent v = some r) (flag : s.rootEdge v = false) :
    Represented (VirtualEdges.addEdge r s p v).1 (rows.attach r p v) := by
  by_cases root : p = r
  · subst p
    have fresh : v ∉ rows.rootIndex r := by
      intro mem
      have edge := (owners s.roots rows.rootIndex _ rep.rootIndex model.roots r v).mp mem
      simp [rootParents,flag] at edge
    simp only [VirtualEdges.addEdge,Rows.attach,ite_true]
    exact ⟨rep.direct,(OwnedChildLists.append_correct_cost s.roots rows.rootIndex r v rep.rootIndex fresh).1⟩
  · have owned := owners s.children rows.direct _ rep.direct model.children
    have listed := (owned r v).mpr raw
    have fresh : v ∉ rows.direct p := fun mem => root (Option.some.inj (((owned p v).mp mem).symm.trans raw))
    simp only [VirtualEdges.addEdge,Rows.attach,ite_eq_right root]
    exact ⟨move_remove_append s.children rows.direct r p v rep.direct (Ne.symm root) listed fresh,rep.rootIndex⟩

theorem add_node (r : α) (s : State α) (rows : Rows α) (v : α)
    (model : Model r s) (rep : Represented s rows) (absent : s.present v = false) :
    Represented (VirtualNodes.addNode r s v).1 (rows.birth r v) := by
  have owned := owners s.children rows.direct _ rep.direct model.children
  have empty : rows.direct v = [] := by
    cases row : rows.direct v with
    | nil => rfl
    | cons w ws => exact False.elim (absent_children r s model v absent w ((owned v w).mp (by simp [row])))
  have fresh : v ∉ rows.direct r := by
    intro mem
    have edge := (owned r v).mp mem
    rw [absent_parent r s model v absent] at edge
    cases edge
  have initialized := empty_row_init s.children rows.direct v rep.direct empty
  exact ⟨(OwnedChildLists.append_correct_cost _ _ r v initialized fresh).1,rep.rootIndex⟩

end DynamicLexBFS.VirtualOrderedEdges
