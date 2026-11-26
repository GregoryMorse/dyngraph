module
public import CircularTree
public import VirtualEdges

@[expose] public section

/-! Delayed-depth edge edits execute indexed circular-list operations.
Theorems refine the existing raw-tree programs under their graph/tree
preconditions, including the separate index of real virtual-root edges. -/
namespace DynamicLexBFS.CircularTreeEdges
open CircularTree OwnedChildOwners
variable {α : Type} [DecidableEq α]

def removeEdge (r : α) (state : State α) (p v : α) : State α × Nat :=
  if p = r then
    let cut := CircularIndexErase.erase state.roots r v
    ({state with roots := cut.1},cut.2+2)
  else
    let moved := CircularIndexTransfer.appendErase state.children p r v
    ({state with parent := writeParent state.parent v (some r),children := moved.1},moved.2+2)

def addEdge (r : α) (state : State α) (p v : α) : State α × Nat :=
  if p = r then
    let added := CircularIndexAppend.append state.roots r v
    ({state with roots := added.1},added.2+2)
  else
    let moved := CircularIndexTransfer.eraseAppend state.children r p v
    ({state with parent := writeParent state.parent v (some p),children := moved.1},moved.2+2)

theorem remove_refines (r : α) (state : State α) (reference : VirtualTree.State α) (p v : α)
    (hr : Related r state reference) (hp : VirtualTree.parent r reference v = some p) :
    Related r (removeEdge r state p v).1 (VirtualEdges.removeEdge r reference p v).1 ∧
      (removeEdge r state p v).2 ≤ 4*(VirtualEdges.removeEdge r reference p v).2 := by
  have hraw : state.parent v = some p := by
    rw [hr.parent]
    exact (VirtualTree.parent_some_raw r reference v p hp).1
  by_cases hpr : p = r
  · subst p
    have hflag : reference.rootEdge v = true :=
      (VirtualTree.parent_some_raw r reference v r hp).2 rfl
    have hroot : VirtualTree.rootParents r reference.rootEdge v = some r := by
      simp [VirtualTree.rootParents,hflag]
    have hi := (hr.rootOwners r v).mpr hroot
    have hc := CircularRelation.erase_refines state.roots reference.roots r v hr.roots hi
    have ho := CircularOwnership.erase_correct state.roots (VirtualTree.rootParents r reference.rootEdge)
      hr.rootOwners r v hroot
    have ho' : CircularOwnership.Owns (CircularIndexErase.erase state.roots r v).1.index
        (VirtualTree.rootParents r (VirtualTree.writeFlag reference.rootEdge v false)) := by
      simpa only [VirtualTree.root_parents_write,Bool.false_eq_true,ite_false] using ho
    simp only [removeEdge,VirtualEdges.removeEdge,ite_true]
    refine ⟨⟨hr.parent,hr.level,hr.present,hr.children,hc.1,hr.childOwners,ho'⟩,?_⟩
    have hb := hc.2
    omega
  · have hi := (hr.childOwners p v).mpr hraw
    have ht := CircularOwnership.none_at state.children.index state.parent hr.childOwners r v
      (by rw [hraw]; simpa using hpr)
    have hc := CircularRelation.append_erase_refines state.children reference.children p r v hr.children hpr hi ht
    obtain ⟨rows,hm,_⟩ := hr.children
    have ho := CircularOwnership.append_erase_correct state.children rows hm state.parent hr.childOwners p r v hraw hpr
    simp only [removeEdge,VirtualEdges.removeEdge,ite_eq_right hpr]
    refine ⟨⟨?_,hr.level,hr.present,hc.1,hr.roots,ho,hr.rootOwners⟩,?_⟩
    · rw [hr.parent]
    · have hb := hc.2
      omega

theorem add_refines (r : α) (state : State α) (reference : VirtualTree.State α) (p v : α)
    (hr : Related r state reference) (hp : reference.parent v = some r) (hf : reference.rootEdge v = false) :
    Related r (addEdge r state p v).1 (VirtualEdges.addEdge r reference p v).1 ∧
      (addEdge r state p v).2 ≤ 4*(VirtualEdges.addEdge r reference p v).2 := by
  have hraw : state.parent v = some r := by rw [hr.parent]; exact hp
  by_cases hpr : p = r
  · subst p
    have hroot : VirtualTree.rootParents r reference.rootEdge v = none := by
      simp [VirtualTree.rootParents,hf]
    have hi := CircularOwnership.none_at state.roots.index (VirtualTree.rootParents r reference.rootEdge)
      hr.rootOwners r v (by rw [hroot]; simp)
    have hc := CircularRelation.append_refines state.roots reference.roots r v hr.roots hi
    obtain ⟨rows,hm,_⟩ := hr.roots
    have ho := CircularOwnership.append_correct state.roots rows hm (VirtualTree.rootParents r reference.rootEdge)
      hr.rootOwners r v hroot
    have ho' : CircularOwnership.Owns (CircularIndexAppend.append state.roots r v).1.index
        (VirtualTree.rootParents r (VirtualTree.writeFlag reference.rootEdge v true)) := by
      simpa only [VirtualTree.root_parents_write,ite_true] using ho
    simp only [addEdge,VirtualEdges.addEdge,ite_true]
    refine ⟨⟨hr.parent,hr.level,hr.present,hr.children,hc.1,hr.childOwners,ho'⟩,?_⟩
    have hb := hc.2
    omega
  · have hi := (hr.childOwners r v).mpr hraw
    have ht := CircularOwnership.none_at state.children.index state.parent hr.childOwners p v
      (by rw [hraw]; simpa using Ne.symm hpr)
    have hc := CircularRelation.erase_append_refines state.children reference.children r p v hr.children (Ne.symm hpr) hi ht
    obtain ⟨rows,hm,_⟩ := hr.children
    have ho := CircularOwnership.erase_append_correct state.children rows hm state.parent hr.childOwners r p v hraw
    simp only [addEdge,VirtualEdges.addEdge,ite_eq_right hpr]
    refine ⟨⟨?_,hr.level,hr.present,hc.1,hr.roots,ho,hr.rootOwners⟩,?_⟩
    · rw [hr.parent]
    · have hb := hc.2
      omega

end DynamicLexBFS.CircularTreeEdges
