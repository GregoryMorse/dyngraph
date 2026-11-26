module
public import PaperTreeWordState

@[expose] public section

namespace DynamicLexBFS.PaperTreeWordSource
open PaperTreeWordState

def node (ins : Bool) (r : Nat) (tree : CircularTree.State Nat) (v : Nat) : CircularTree.State Nat :=
  if ins then (PaperTreeEdits.addNode r tree v).value else (PaperTreeEdits.removeNode r tree v).value

def nodeReference (ins : Bool) (r : Nat) (tree : VirtualTree.State Nat) (v : Nat) : VirtualTree.State Nat :=
  if ins then (VirtualNodes.addNode r tree v).1 else (VirtualNodeRemoval.removeNode r tree v).1

def NodePre (ins : Bool) (r : Nat) (tree : VirtualTree.State Nat) (v : Nat) : Prop :=
  if ins then tree.present v=false else
    tree.parent v=some r ∧ tree.rootEdge v=false ∧ ∀ w,tree.parent w≠some v

theorem absent_init (r : Nat) (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat) (v : Nat)
    (hr : CircularTree.Related r tree reference) (hm : VirtualTree.Model r reference) (hv : reference.present v=false) :
    (PaperChildIndex.initOwner tree.children v).value=tree.children := by
  exact (PaperChildWordModel.empty_owner tree.children reference.children tree.parent hr.children hr.childOwners v
    (by rw [hr.parent];exact VirtualTree.absent_children r reference hm v hv)).2

theorem node_fields (ins : Bool) (r : Nat) (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat)
    (v : Nat) (visited done : Nat → Bool) (bounds : Nat → Option Nat)
    (hr : CircularTree.Related r tree reference) (hm : VirtualTree.Model r reference) (hp : NodePre ins r reference v) :
    (node ins r tree v).children=(PaperRowWordProgram.source ins tree.children r v).value ∧
    (node ins r tree v).roots=tree.roots ∧
    PaperDynamicScalar.project (node ins r tree v) visited done bounds=
      PaperScalarMaintenance.nodeSource ins (PaperDynamicScalar.project tree visited done bounds) r v := by
  refine ⟨?_,?_,(PaperScalarMaintenance.node_project ins tree visited done bounds r v).symm⟩
  · cases ins with
    | true =>
      have hi := absent_init r tree reference v hr hm hp
      simp only [node,ite_true,PaperTreeEdits.addNode,hi,PaperRowWordProgram.source]
    | false => rfl
  · cases ins <;> rfl

theorem node_valid (ins : Bool) (r : Nat) (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat)
    (v : Nat) (hr : CircularTree.Related r tree reference) (hm : VirtualTree.Model r reference)
    (hp : NodePre ins r reference v) :
    CircularTree.Related r (node ins r tree v) (nodeReference ins r reference v) ∧
      VirtualTree.Model r (nodeReference ins r reference v) := by
  cases ins with
  | true =>
    have h := (CircularTreeNodes.add_refines r tree reference v hr hm hp).1
    rw [←(PaperTreeEdits.addNode_refines r tree v).1] at h
    exact ⟨h,(VirtualNodes.add_correct_cost r reference v hm hp).1⟩
  | false =>
    have h := (CircularTreeNodes.remove_refines r tree reference v hr hp.1).1
    rw [←(PaperTreeEdits.removeNode_refines r tree v).1] at h
    exact ⟨h,(VirtualNodeRemoval.correct_cost r reference v hm hp.1 hp.2.1 hp.2.2).1⟩

def edge (ins : Bool) (r : Nat) (tree : CircularTree.State Nat) (p v : Nat) : CircularTree.State Nat :=
  if ins then (PaperTreeEdits.addEdge r tree p v).value else (PaperTreeEdits.removeEdge r tree p v).value

def moved (ins : Bool) (r p v : Nat) (children : CircularIndex.State Nat Nat) :=
  PaperRowWordProgram.transferSource (!ins) children (if ins then r else p) (if ins then p else r) v

def edgeReference (ins : Bool) (r : Nat) (tree : VirtualTree.State Nat) (p v : Nat) : VirtualTree.State Nat :=
  if ins then (VirtualEdges.addEdge r tree p v).1 else (VirtualEdges.removeEdge r tree p v).1

def EdgePre (ins : Bool) (r : Nat) (tree : VirtualTree.State Nat) (p v : Nat) : Prop :=
  if ins then tree.parent v=some r ∧ tree.rootEdge v=false ∧ tree.present p=true
  else VirtualTree.parent r tree v=some p

theorem edge_shape (ins : Bool) (r : Nat) (tree : CircularTree.State Nat) (p v : Nat) :
    edge ins r tree p v=if p=r then
      {tree with roots := (PaperRowWordProgram.source ins tree.roots r v).value}
    else {tree with parent := OwnedChildOwners.writeParent tree.parent v (some (if ins then p else r)),
                    children := (moved ins r p v tree.children).value} := by
  cases ins <;> by_cases hp : p=r <;>
    simp [edge,PaperTreeEdits.addEdge,PaperTreeEdits.removeEdge,moved,PaperRowWordProgram.transferSource,
      PaperRowWordProgram.source,hp]

theorem edge_project (ins : Bool) (r : Nat) (tree : CircularTree.State Nat) (p v : Nat)
    (visited done : Nat → Bool) (bounds : Nat → Option Nat) :
    PaperDynamicScalar.project (edge ins r tree p v) visited done bounds=
      if p=r then PaperDynamicScalar.project tree visited done bounds else
        PaperDynamicScalar.put (PaperDynamicScalar.project tree visited done bounds) .parent v (some (if ins then p else r)) := by
  rw [edge_shape]
  by_cases hp : p=r
  · rw [ite_eq_left hp,ite_eq_left hp]
    funext f q;cases f <;> rfl
  · rw [ite_eq_right hp,ite_eq_right hp]
    funext f q
    by_cases hq : q=v <;> cases f <;>
      simp [PaperDynamicScalar.project,PaperDynamicScalar.put,OwnedChildOwners.writeParent,hq]

theorem edge_valid (ins : Bool) (r : Nat) (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat)
    (p v : Nat) (hr : CircularTree.Related r tree reference) (hm : VirtualTree.Model r reference)
    (hp : EdgePre ins r reference p v) :
    CircularTree.Related r (edge ins r tree p v) (edgeReference ins r reference p v) ∧
      VirtualTree.Model r (edgeReference ins r reference p v) := by
  cases ins with
  | true =>
    have h := (CircularTreeEdges.add_refines r tree reference p v hr hp.1 hp.2.1).1
    rw [←(PaperTreeEdits.add_refines r tree p v).1] at h
    exact ⟨h,(VirtualEdges.add_correct_cost r reference p v hm hp.1 hp.2.1 hp.2.2).1⟩
  | false =>
    have h := (CircularTreeEdges.remove_refines r tree reference p v hr hp).1
    rw [←(PaperTreeEdits.remove_refines r tree p v).1] at h
    exact ⟨h,(VirtualEdges.remove_correct_cost r reference p v hm hp).1⟩

end DynamicLexBFS.PaperTreeWordSource
