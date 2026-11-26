module
public import OrdinaryBFSAdjacencyEdit

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. The graph update edits the existing
forward and reverse indexes in sequence. The membership and storage
proof includes the state between those two writes. -/
namespace DynamicLexBFS.OrdinaryBFSGraphEdit
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSAdjacencyEdit OrdinaryBFSAdjacencyStorage
open OrdinaryBFSCandidateStorage OrdinaryBFSOwnedLinkFrame OrdinaryBFSChildFamilyStorage
variable {α : Type} [DecidableEq α]

structure GraphIndex (α : Type) where
  successor : Index α
  predecessor : Index α

structure Stores (s : GraphIndex α) (E : α → α → Bool)
    (succ pred : α → List α) : Prop where
  forward : Represents s.successor succ
  reverse : Represents s.predecessor pred
  successor : ∀ p v, v ∈ succ p ↔ E p v = true
  predecessor : ∀ p v, p ∈ pred v ↔ E p v = true
  forwardSupport : MemberSupport s.successor.links succ
  reverseSupport : MemberSupport s.predecessor.links pred

def writeForward (insert : Bool) (s : GraphIndex α) (x y : α) : GraphIndex α × Nat :=
  let wrote := editIndexed insert s.successor x y
  ({s with successor := wrote.1},wrote.2)

def writeReverse (insert : Bool) (s : GraphIndex α) (x y : α) : GraphIndex α × Nat :=
  let wrote := editIndexed insert s.predecessor y x
  ({s with predecessor := wrote.1},wrote.2)

def edit (insert : Bool) (s : GraphIndex α) (x y : α) : GraphIndex α × Nat :=
  let first := writeForward insert s x y
  let last := writeReverse insert first.1 x y
  (last.1,first.2+last.2)

theorem successor_exact (insert : Bool) (E : α → α → Bool) (succ : α → List α) (x y : α)
    (rows : ∀ p v, v ∈ succ p ↔ E p v = true) (unique : ∀ p, (succ p).Nodup) :
    ∀ p v, v ∈ editRows insert succ x y p ↔ Dynamic.update insert E x y p v = true := by
  intro p v
  rw [row_membership insert succ x y p v unique]
  by_cases tail : p = x <;> by_cases head : v = y <;> simp [Dynamic.update,Dynamic.changed,tail,head,rows]

theorem predecessor_exact (insert : Bool) (E : α → α → Bool) (pred : α → List α) (x y : α)
    (rows : ∀ p v, p ∈ pred v ↔ E p v = true) (unique : ∀ p, (pred p).Nodup) :
    ∀ p v, p ∈ editRows insert pred y x v ↔ Dynamic.update insert E x y p v = true := by
  intro p v
  rw [row_membership insert pred y x v p unique]
  by_cases tail : p = x <;> by_cases head : v = y <;> simp [Dynamic.update,Dynamic.changed,tail,head,rows]

theorem table_read (E : α → α → Bool) (s : GraphIndex α) (succ pred : α → List α)
    (h : Stores s E succ pred) (v : α) :
    read s.successor v = some (succ v,(succ v).length+2) ∧
      read s.predecessor v = some (pred v,(pred v).length+2) :=
  ⟨read_correct_cost _ _ v h.forward,read_correct_cost _ _ v h.reverse⟩

theorem edit_correct (insert : Bool) (E : α → α → Bool) (s : GraphIndex α) (succ pred : α → List α)
    (h : Stores s E succ pred) (x y : α) :
    Stores (edit insert s x y).1 (Dynamic.update insert E x y)
      (editRows insert succ x y) (editRows insert pred y x) ∧ (edit insert s x y).2 ≤ 20 := by
  obtain ⟨forward,frontLinks,frontCost⟩ := edit_refines insert s.successor succ x y h.forward h.forwardSupport
  obtain ⟨reverse,backLinks,backCost⟩ := edit_refines insert s.predecessor pred y x h.reverse h.reverseSupport
  refine ⟨⟨forward,reverse,?_,?_,frontLinks,backLinks⟩,?_⟩
  · exact successor_exact insert E succ x y h.successor
      (OwnedChildMove.row_nodup s.successor.links succ h.forward.rows_linked)
  · exact predecessor_exact insert E pred x y h.predecessor
      (OwnedChildMove.row_nodup s.predecessor.links pred h.reverse.rows_linked)
  · change (editIndexed insert s.successor x y).2 + (editIndexed insert s.predecessor y x).2 ≤ 20
    omega

theorem rows_grow_by_at_most_one (insert : Bool) (rows : α → List α) (p v : α) (vertices : List α)
    (unique : ∀ a, (rows a).Nodup) (distinct : (outgoing vertices (editRows insert rows p v)).Nodup) :
    (outgoing vertices (editRows insert rows p v)).length ≤ (outgoing vertices rows).length+1 := by
  have subset : outgoing vertices (editRows insert rows p v) ⊆ (p,v)::outgoing vertices rows := by
    rintro ⟨q,w⟩ present
    obtain ⟨owner,listed,neighbor,member,arg⟩ := (slot_member (fun a b => (a,b)) vertices _ _).mp present
    cases arg
    by_cases edited : q = p ∧ w = v
    · rcases edited with ⟨rfl,rfl⟩
      exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      have past : w ∈ rows q := by
        simpa only [row_membership insert rows p v q w unique,ite_eq_right edited] using member
      exact (slot_member (fun a b => (a,b)) vertices _ _).mpr ⟨q,listed,w,past,rfl⟩
  simpa only [List.length_cons] using distinct.length_le_of_subset subset

omit [DecidableEq α] in
theorem mirrored_size (vertices : List α) (pred : α → List α) :
    (outgoing vertices pred).length = (incoming vertices pred).length := by
  induction vertices with
  | nil => rfl
  | cons v tail ih => simp [outgoing,incoming,slots] at ih ⊢

def TableFits (s : Index α) (n m : Nat) : Prop :=
  ∃ (keys : List (OwnedChildLists.Address α)) (pairs : List (α × α)),
    DefaultOutside s.links keys ∧ (∀ p v, (p,v) ∉ pairs → s.seen (p,v) = false) ∧
    keys.length ≤ n+m ∧ pairs.length ≤ m

omit [DecidableEq α] in
theorem fit_table (s : Index α) (rows : α → List α) (h : Represents s rows)
    (sparse : MemberSupport s.links rows) (vertices : List α) (all : ∀ v, v ∈ vertices)
    (unique : vertices.Nodup) (m : Nat) (fits : (outgoing vertices rows).length ≤ m) :
    TableFits s vertices.length m := by
  classical
  obtain ⟨keys,linked,seen,_,bound⟩ :=
    table_bound s rows h sparse (fun p v => decide (v ∈ rows p)) (fun _ _ hit => decide_eq_true hit) rows
      (fun _ _ => ⟨decide_eq_true,of_decide_eq_true⟩) vertices all unique
  exact ⟨keys,outgoing vertices rows,linked,seen,by omega,fits⟩

theorem edit_peak (insert : Bool) (E : α → α → Bool) (s : GraphIndex α) (succ pred : α → List α)
    (h : Stores s E succ pred) (vertices : List α) (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup)
    (x y : α) :
    let n := vertices.length
    let m := (outgoing vertices succ).length
    let middle := (writeForward insert s x y).1
    let result := (edit insert s x y).1
    TableFits s.successor n m ∧ TableFits s.predecessor n m ∧
      TableFits middle.successor n (m+1) ∧ TableFits middle.predecessor n m ∧
      TableFits result.successor n (m+1) ∧ TableFits result.predecessor n (m+1) := by
  let m := (outgoing vertices succ).length
  let front := editRows insert succ x y
  let back := editRows insert pred y x
  have F := OwnedChildMove.row_nodup s.successor.links succ h.forward.rows_linked
  have R := OwnedChildMove.row_nodup s.predecessor.links pred h.reverse.rows_linked
  have oldCounts := (adjacency_entries E vertices succ pred all unique h.successor h.predecessor F R).2.2.2
  have revCount : (outgoing vertices pred).length = m := by
    rw [mirrored_size]
    dsimp [m]
    omega
  obtain ⟨forward,frontLinks,_⟩ := edit_refines insert s.successor succ x y h.forward h.forwardSupport
  obtain ⟨reverse,backLinks,_⟩ := edit_refines insert s.predecessor pred y x h.reverse h.reverseSupport
  have frontDistinct := slots_nodup (fun p v => (p,v)) front (fun _ _ _ _ eq => Prod.mk.inj eq)
    (OwnedChildMove.row_nodup _ _ forward.rows_linked) vertices unique
  have backDistinct := slots_nodup (fun p v => (p,v)) back (fun _ _ _ _ eq => Prod.mk.inj eq)
    (OwnedChildMove.row_nodup _ _ reverse.rows_linked) vertices unique
  have oldFront := fit_table s.successor succ h.forward h.forwardSupport vertices all unique m (Nat.le_refl m)
  have oldBack := fit_table s.predecessor pred h.reverse h.reverseSupport vertices all unique m (Nat.le_of_eq revCount)
  have newFront := fit_table _ front forward frontLinks vertices all unique (m+1)
    (rows_grow_by_at_most_one insert succ x y vertices F frontDistinct)
  have newBack := fit_table _ back reverse backLinks vertices all unique (m+1)
    (by rw [←revCount]; exact rows_grow_by_at_most_one insert pred y x vertices R backDistinct)
  exact ⟨oldFront,oldBack,newFront,oldBack,newFront,newBack⟩

end DynamicLexBFS.OrdinaryBFSGraphEdit
