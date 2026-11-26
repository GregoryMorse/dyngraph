module
public import ArxivBFSMonotonic

@[expose] public section
set_option autoImplicit false
namespace DynamicLexBFS.ArxivBFSNonTreeDeletion
open Completion Relabel ActualDistances ArxivBFSBridge
variable {α : Type}

theorem delete_edge_preserved [DecidableEq α] (E : α → α → Bool) (x y u v : α)
    (kept : ¬(u=x ∧ v=y)) : Dynamic.update false E x y u v=E u v := by
  by_cases hx : u=x
  · have hy : v≠y := by intro hy; exact kept ⟨hx,hy⟩
    simp [Dynamic.update,Dynamic.changed,hx,hy]
  · simp [Dynamic.update,hx]

theorem find_preserved (L : List α) (A B : α → Bool) :
    (∀ v, B v=true → A v=true) →
    (∀ v, L.find? A=some v → B v=true) → L.find? B=L.find? A := by
  induction L with
  | nil => intro _ _; rfl
  | cons a L ih =>
    intro sub keep
    cases ha : A a with
    | true =>
      have hb : B a=true := keep a (by simp [ha])
      simp [ha,hb]
    | false =>
      have hb : B a=false := by
        cases h : B a with
        | false => rfl
        | true => have bad:=sub a h; rw [ha] at bad; contradiction
      have tailKeep : ∀ v, L.find? A=some v → B v=true := by
        intro v hv
        apply keep v
        simpa [ha] using hv
      simpa [ha,hb] using ih sub tailKeep

theorem first_unchanged [DecidableEq α] (E : α → α → Bool) (r x y : α) (order : List α)
    (nontree : ParentState.first E r order y≠some x) :
    ParentState.first (Dynamic.update false E x y) r order=ParentState.first E r order := by
  funext v
  by_cases root : v=r
  · simp [ParentState.first,root]
  · simp only [ParentState.first,ite_eq_right root]
    apply find_preserved
    · intro p hp
      exact ArxivBFSMonotonic.delete_included E x y p v hp
    · intro p hp
      have kept : ¬(p=x ∧ v=y) := by
        rintro ⟨rfl,rfl⟩
        apply nontree
        simpa only [ParentState.first,ite_eq_right root] using hp
      rw [delete_edge_preserved E x y p v kept]
      exact List.find?_some (p := fun p => E p v) hp

theorem parent_edges_retained [DecidableEq α] (E : α → α → Bool) (r x y : α)
    (order : List α) (parent : α → Option α) (level : α → Nat)
    (valid : ValidView E r order parent level) (nontree : parent y≠some x)
    (v p : α) (hp : parent v=some p) : Dynamic.update false E x y p v=true := by
  have vr : v≠r := by
    intro vr
    subst v
    rw [valid.root_parent] at hp
    contradiction
  have hv : v∈order := by
    by_cases inside : v∈order
    · exact inside
    · rw [valid.outside v inside] at hp
      contradiction
  obtain ⟨q,_,edge,hq,_⟩:=valid.parents v hv vr
  have same : q=p := Option.some.inj (hq.symm.trans hp)
  subst q
  have kept : ¬(p=x ∧ v=y) := by rintro ⟨rfl,rfl⟩; exact nontree hp
  rw [delete_edge_preserved E x y p v kept]
  exact edge

theorem parent_walk_survives [DecidableEq α] (E : α → α → Bool) (r x y : α)
    (order : List α) (parent : α → Option α) (level : α → Nat)
    (valid : ValidView E r order parent level) (nontree : parent y≠some x)
    (v : α) (k : Nat) (walk : ParentWalk parent r v k) :
    Metric.Walk (Dynamic.update false E x y) r v k := by
  induction walk with
  | root => exact .root
  | step _ hp ih => exact .step ih (parent_edges_retained E r x y order parent level valid nontree _ _ hp)

theorem reach_unchanged [DecidableEq α] (E : α → α → Bool) (r x y : α)
    (order : List α) (parent : α → Option α) (level : α → Nat)
    (valid : ValidView E r order parent level) (nontree : parent y≠some x) (v : α) :
    Reachable (Dynamic.update false E x y) r v ↔ Reachable E r v := by
  constructor
  · exact ArxivBFSMonotonic.deletion_reach E r x y v
  · intro reached
    have hv : v∈order := (valid.bfs.2.2.1 v).mp reached
    exact Metric.walk_reachable _ r (parent_walk_survives E r x y order parent level valid nontree v _
      (parent_chain E r order parent level valid v hv))

theorem shortest_unchanged [DecidableEq α] (E : α → α → Bool) (r x y : α)
    (order : List α) (parent : α → Option α) (level : α → Nat)
    (valid : ValidView E r order parent level) (nontree : parent y≠some x) :
    ShortestOn (Dynamic.update false E x y) r order level := by
  intro v hv
  refine ⟨parent_walk_survives E r x y order parent level valid nontree v _
    (parent_chain E r order parent level valid v hv),?_⟩
  intro k walk
  exact (valid.shortest v hv).2 k
    (ArxivBFSMonotonic.walk_mono _ E (ArxivBFSMonotonic.delete_included E x y) r v k walk)

theorem deleted_edge_identified [DecidableEq α] (E : α → α → Bool) (x y u v : α)
    (hit : E u v=true) (gone : Dynamic.update false E x y u v=false) : u=x ∧ v=y := by
  by_cases changed : u=x ∧ v=y
  · exact changed
  · have same:=delete_edge_preserved E x y u v changed
    rw [same,hit] at gone
    contradiction

theorem find_prefix (order : List α) (A : α → Bool) (i : Nat) (p : α)
    (found : (order.take i).find? A=some p) : order.find? A=some p := by
  have combined : (order.take i++order.drop i).find? A=some p := by
    rw [List.find?_append,found]
    rfl
  simpa only [List.take_append_drop] using combined

theorem find_at (order : List α) (r : α) (A : α → Bool) (i : Nat)
    (hi : i<order.length) (noneBefore : (order.take i).find? A=none)
    (hit : A (position order r i)=true) : order.find? A=some (position order r i) := by
  have headHit : A order[i]=true := by simpa only [position_eq order r i hi] using hit
  have combined : (order.take i++order.drop i).find? A=some (position order r i) := by
    rw [List.find?_append,noneBefore]
    change (order.drop i).find? A=some (position order r i)
    rw [List.drop_eq_getElem_cons hi,List.find?_cons,headHit]
    change some order[i]=some (position order r i)
    exact congrArg some (position_eq order r i hi).symm
  simpa only [List.take_append_drop] using combined

theorem prefix_witness (order : List α) (r : α) (A B : α → Bool) (i : Nat) (p : α)
    (same : order.find? B=order.find? A) (found : (order.take i).find? A=some p) :
    ∃ q, q<i ∧ B (position order r q)=true := by
  have whole : order.find? B=some p := same.trans (find_prefix order A i p found)
  have member:=List.mem_of_find?_eq_some found
  obtain ⟨q,hq,hqp⟩:=List.mem_take_iff_getElem.mp member
  have qn : q<order.length := by omega
  refine ⟨q,by omega,?_⟩
  rw [position_eq order r q qn,hqp]
  exact List.find?_some (p := B) whole

theorem three_point_unchanged [DecidableEq α] (E : α → α → Bool) (r x y : α)
    (order : List α) (old : BFSOrder E r order)
    (nontree : ParentState.first E r order y≠some x) :
    ThreePoint (Dynamic.update false E x y) r order := by
  intro i j k hij hjk hk hik hnot
  have hi : i<order.length := by omega
  have hj : j<order.length := by omega
  have rootAtZero : position order r 0=r := by
    simpa [position,List.getD_eq_getElem?_getD,←List.head?_eq_getElem?] using
      congrArg (fun z => z.getD r) old.1
  have middleNotRoot : position order r j≠r := by
    intro same
    have indexZero:=(List.Nodup.getD_inj hj (by omega) old.2.1).mp (same.trans rootAtZero.symm)
    omega
  have firstSame : order.find? (fun p => Dynamic.update false E x y p (position order r j))=
      order.find? (fun p => E p (position order r j)) := by
    have first:=congrFun (first_unchanged E r x y order nontree) (position order r j)
    simpa only [ParentState.first,ite_eq_right middleNotRoot] using first
  cases found : (order.take i).find? (fun p => E p (position order r j)) with
  | some p => exact prefix_witness order r _ _ i p firstSame found
  | none =>
    have oldMiss : E (position order r i) (position order r j)=false := by
      cases hit : E (position order r i) (position order r j) with
      | false => rfl
      | true =>
        have changed:=deleted_edge_identified E x y _ _ hit hnot
        have selected : ParentState.first E r order (position order r j)=some (position order r i) := by
          have whole:=find_at order r (fun p => E p (position order r j)) i hi found hit
          simpa only [ParentState.first,ite_eq_right middleNotRoot] using whole
        rw [changed.1,changed.2] at selected
        exact False.elim (nontree selected)
    have oldHit:=ArxivBFSMonotonic.delete_included E x y _ _ hik
    obtain ⟨q,hqi,hqj⟩:=old.2.2.2 i j k hij hjk hk oldHit oldMiss
    have qn : q<order.length := by omega
    have member : position order r q∈order.take i := by
      rw [position_eq order r q qn]
      exact List.mem_take_iff_getElem.mpr ⟨q,by omega,rfl⟩
    exact False.elim (((List.find?_eq_none.mp found) _ member) hqj)

theorem delete_nontree_correct [DecidableEq α] (E : α → α → Bool) (r x y : α)
    (order : List α) (parent : α → Option α) (level : α → Nat)
    (valid : ValidView E r order parent level) (earliest : parent=ParentState.first E r order)
    (nontree : parent y≠some x) :
    ValidView (Dynamic.update false E x y) r order parent level ∧
      parent=ParentState.first (Dynamic.update false E x y) r order := by
  have firstNonTree : ParentState.first E r order y≠some x := by rw [←earliest]; exact nontree
  have firstSame:=first_unchanged E r x y order firstNonTree
  refine ⟨?_,earliest.trans firstSame.symm⟩
  refine ⟨⟨valid.bfs.1,valid.bfs.2.1,?_,three_point_unchanged E r x y order valid.bfs firstNonTree⟩,
    valid.root_parent,shortest_unchanged E r x y order parent level valid nontree,
    valid.root_level,valid.sorted,valid.outside,?_⟩
  · intro v
    exact (reach_unchanged E r x y order parent level valid nontree v).trans (valid.bfs.2.2.1 v)
  · intro v hv vr
    obtain ⟨p,hp,_,parentEq,levelEq⟩:=valid.parents v hv vr
    exact ⟨p,hp,parent_edges_retained E r x y order parent level valid nontree v p parentEq,parentEq,levelEq⟩

end DynamicLexBFS.ArxivBFSNonTreeDeletion
