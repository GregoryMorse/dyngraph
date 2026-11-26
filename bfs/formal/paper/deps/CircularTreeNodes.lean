module
public import CircularTreeEdges
public import VirtualNodeRemoval

@[expose] public section

/-! Node creation and isolated-node removal refine the existing tree
programs through indexed owner creation and list edits. -/
namespace DynamicLexBFS.CircularTreeNodes
open CircularTree OwnedChildOwners
variable {α : Type} [DecidableEq α]

def addNode (r : α) (state : State α) (v : α) : State α × Nat :=
  let prepared := CircularIndexInit.initOwner state.children v
  let added := CircularIndexAppend.append prepared.1 r v
  ({state with
      parent := writeParent state.parent v (some r)
      level := fun w => if w = v then some ((state.level r).getD 0+1) else state.level w
      present := VirtualTree.writeFlag state.present v true
      children := added.1},prepared.2+added.2+5)

def removeNode (r : α) (state : State α) (v : α) : State α × Nat :=
  let cut := CircularIndexErase.erase state.children r v
  ({state with
      parent := writeParent state.parent v none
      level := fun w => if w = v then none else state.level w
      present := VirtualTree.writeFlag state.present v false
      children := cut.1},cut.2+5)

theorem add_refines (r : α) (state : State α) (reference : VirtualTree.State α) (v : α)
    (hr : Related r state reference) (hm : VirtualTree.Model r reference) (hv : reference.present v = false) :
    Related r (addNode r state v).1 (VirtualNodes.addNode r reference v).1 ∧
      (addNode r state v).2 ≤ 4*(VirtualNodes.addNode r reference v).2 := by
  have hp : state.parent v = none := by
    rw [hr.parent]
    exact VirtualTree.absent_parent r reference hm v hv
  have hleaf : ∀ w, state.parent w ≠ some v := by
    rw [hr.parent]
    exact VirtualTree.absent_children r reference hm v hv
  have hinit := CircularIndexInit.init_refines state.children reference.children state.parent
    hr.children hr.childOwners v hleaf
  have hi := CircularOwnership.none_at (CircularIndexInit.initOwner state.children v).1.index state.parent
    hinit.2.1 r v (by rw [hp]; simp)
  have hadd := CircularRelation.append_refines (CircularIndexInit.initOwner state.children v).1
    (OwnedChildFamily.initNode reference.children v).1 r v hinit.1 hi
  obtain ⟨rows,hmodel,_⟩ := hinit.1
  have ho := CircularOwnership.append_correct (CircularIndexInit.initOwner state.children v).1 rows hmodel
    state.parent hinit.2.1 r v hp
  refine ⟨⟨?_,?_,?_,hadd.1,hr.roots,ho,hr.rootOwners⟩,?_⟩
  · change writeParent state.parent v (some r) = writeParent reference.parent v (some r)
    rw [hr.parent]
  · change (fun w => if w = v then some ((state.level r).getD 0+1) else state.level w) = _
    rw [hr.level]
    rfl
  · change VirtualTree.writeFlag state.present v true = VirtualTree.writeFlag reference.present v true
    rw [hr.present]
  · change (CircularIndexInit.initOwner state.children v).2+
        (CircularIndexAppend.append (CircularIndexInit.initOwner state.children v).1 r v).2+5 ≤
      4*((OwnedChildFamily.initNode reference.children v).2+
        (OwnedChildLists.append (OwnedChildFamily.initNode reference.children v).1 r v).2+5)
    have hb := hinit.2.2
    have ha := hadd.2
    omega

theorem remove_refines (r : α) (state : State α) (reference : VirtualTree.State α) (v : α)
    (hr : Related r state reference) (hp : reference.parent v = some r) :
    Related r (removeNode r state v).1 (VirtualNodeRemoval.removeNode r reference v).1 ∧
      (removeNode r state v).2 ≤ 4*(VirtualNodeRemoval.removeNode r reference v).2 := by
  have hraw : state.parent v = some r := by rw [hr.parent]; exact hp
  have hi := (hr.childOwners r v).mpr hraw
  have hc := CircularRelation.erase_refines state.children reference.children r v hr.children hi
  have ho := CircularOwnership.erase_correct state.children state.parent hr.childOwners r v hraw
  refine ⟨⟨?_,?_,?_,hc.1,hr.roots,ho,hr.rootOwners⟩,?_⟩
  · change writeParent state.parent v none = writeParent reference.parent v none
    rw [hr.parent]
  · change (fun w => if w = v then none else state.level w) = _
    rw [hr.level]
    rfl
  · change VirtualTree.writeFlag state.present v false = VirtualTree.writeFlag reference.present v false
    rw [hr.present]
  · change (CircularIndexErase.erase state.children r v).2+5 ≤
      4*((OwnedChildRelease.remove reference.children r v).2+5)
    have hb := hc.2
    omega

end DynamicLexBFS.CircularTreeNodes
