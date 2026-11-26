module
public import PaperTreeReadWord

@[expose] public section

namespace DynamicLexBFS.PaperTreePrepareSource

def prepare (r : Nat) (tree : CircularTree.State Nat) (v : Nat) := (PaperTreeEdits.prepare r tree v).value
def prepared (r : Nat) (tree : VirtualTree.State Nat) (v : Nat) := (VirtualPrepare.prepare r tree v).1

theorem shape (r : Nat) (tree : CircularTree.State Nat) (v : Nat) :
    prepare r tree v=match tree.parent v with
    | none => PaperTreeWordSource.node true r tree v
    | some p => if p≠r ∨ CircularTree.rootEdge r tree v=true then PaperTreeWordSource.edge false r tree p v else tree := by
  cases hp : tree.parent v with
  | none => simp only [prepare,PaperTreeEdits.prepare,hp,PaperTreeWordSource.node,ite_true]
  | some p =>
    have hedge := (PaperTreeEdits.rootEdge_refines r tree v).1
    by_cases he : p≠r ∨ CircularTree.rootEdge r tree v=true
    · simp only [prepare,PaperTreeEdits.prepare,hp,hedge,ite_eq_left he,
        PaperTreeWordSource.edge,Bool.false_eq_true,ite_false]
    · simp only [prepare,PaperTreeEdits.prepare,hp,hedge,ite_eq_right he]

theorem valid (r : Nat) (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat) (v : Nat)
    (hr : CircularTree.Related r tree reference) (hm : VirtualTree.Model r reference) (hv : v≠r) :
    CircularTree.Related r (prepare r tree v) (prepared r reference v) ∧
      VirtualPrepare.Prepared r reference v (prepared r reference v) := by
  have h := (CircularTreePrepare.refines r tree reference v hr hm hv).1
  rw [←(PaperTreeEdits.prepare_refines r tree v).1] at h
  exact ⟨h,(VirtualPrepare.correct_cost r reference v hm hv).1⟩

theorem root_level_room (bits r : Nat) (tree : CircularTree.State Nat) (reference : VirtualTree.State Nat)
    (hr : CircularTree.Related r tree reference) (hm : VirtualTree.Model r reference) (hb : 3≤bits) :
    (tree.level r).getD 0+1<2^bits := by
  rw [hr.level,hm.root_level]
  change 1<2^bits
  have h := Nat.pow_le_pow_right (by decide : 1≤2) hb
  omega

theorem moved_counter (ins : Bool) (r p v : Nat) (children : CircularIndex.State Nat Nat) :
    (PaperTreeWordSource.moved ins r p v children).value.nextId≤children.nextId+2 := by
  cases ins with
  | true =>
    have h1 : (PaperChildIndex.erase children r v).value.nextId≤children.nextId+1 :=
      PaperRowWordProgram.source_counter false children r v
    have h2 : (PaperChildIndex.append (PaperChildIndex.erase children r v).value p v).value.nextId≤
        (PaperChildIndex.erase children r v).value.nextId+1 :=
      PaperRowWordProgram.source_counter true (PaperChildIndex.erase children r v).value p v
    change (PaperChildIndex.append (PaperChildIndex.erase children r v).value p v).value.nextId≤children.nextId+2
    omega
  | false =>
    have h1 : (PaperChildIndex.append children r v).value.nextId≤children.nextId+1 :=
      PaperRowWordProgram.source_counter true children r v
    have h2 : (PaperChildIndex.erase (PaperChildIndex.append children r v).value p v).value.nextId≤
        (PaperChildIndex.append children r v).value.nextId+1 :=
      PaperRowWordProgram.source_counter false (PaperChildIndex.append children r v).value p v
    change (PaperChildIndex.erase (PaperChildIndex.append children r v).value p v).value.nextId≤children.nextId+2
    omega

theorem node_frontier (ins : Bool) (r : Nat) (tree : CircularTree.State Nat) (v : Nat) :
    (PaperTreeWordSource.node ins r tree v).children.nextId≤tree.children.nextId+1 ∧
      (PaperTreeWordSource.node ins r tree v).roots.nextId=tree.roots.nextId := by
  refine ⟨?_,?_⟩
  · cases ins with
    | true =>
      have h := PaperRowWordProgram.source_counter true (PaperChildIndex.initOwner tree.children v).value r v
      change (PaperChildIndex.append (PaperChildIndex.initOwner tree.children v).value r v).value.nextId≤tree.children.nextId+1
      exact h
    | false => exact PaperRowWordProgram.source_counter false tree.children r v
  · cases ins <;> rfl

theorem edge_frontier (ins : Bool) (r : Nat) (tree : CircularTree.State Nat) (p v : Nat) :
    (PaperTreeWordSource.edge ins r tree p v).children.nextId≤tree.children.nextId+2 ∧
      (PaperTreeWordSource.edge ins r tree p v).roots.nextId≤tree.roots.nextId+1 := by
  rw [PaperTreeWordSource.edge_shape]
  by_cases hp : p=r
  · rw [ite_eq_left hp]
    exact ⟨by change tree.children.nextId≤tree.children.nextId+2;omega,
      PaperRowWordProgram.source_counter ins tree.roots r v⟩
  · rw [ite_eq_right hp]
    exact ⟨moved_counter ins r p v tree.children,by change tree.roots.nextId≤tree.roots.nextId+1;omega⟩

theorem frontier (r : Nat) (tree : CircularTree.State Nat) (v : Nat) :
    (prepare r tree v).children.nextId≤tree.children.nextId+2 ∧
      (prepare r tree v).roots.nextId≤tree.roots.nextId+1 := by
  rw [shape]
  cases hp : tree.parent v with
  | none =>
    have h := node_frontier true r tree v
    exact ⟨Nat.le_trans h.1 (by omega),by rw [h.2];omega⟩
  | some p =>
    dsimp only
    by_cases he : p≠r ∨ CircularTree.rootEdge r tree v=true
    · rw [ite_eq_left he];exact edge_frontier false r tree p v
    · rw [ite_eq_right he];exact ⟨by omega,by omega⟩

end DynamicLexBFS.PaperTreePrepareSource
