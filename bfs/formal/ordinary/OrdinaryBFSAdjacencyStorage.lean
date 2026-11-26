module
public import OrdinaryBFSFiniteHistory

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. The two adjacency indexes represent
sets. Count resident entries of their actual rows, once in each direction,
without assuming a bound on either row length or total adjacency storage. -/
namespace DynamicLexBFS.OrdinaryBFSAdjacencyStorage
variable {α : Type}

def slots (tag : α → α → α × α) (vertices : List α) (rows : α → List α) : List (α × α) :=
  vertices.flatMap (fun u => (rows u).map (tag u))

def outgoing (vertices : List α) (succ : α → List α) : List (α × α) :=
  slots (fun u v => (u,v)) vertices succ

def incoming (vertices : List α) (pred : α → List α) : List (α × α) :=
  slots (fun v u => (u,v)) vertices pred

theorem slot_member (tag : α → α → α × α) (vertices : List α) (rows : α → List α)
    (entry : α × α) :
    entry ∈ slots tag vertices rows ↔ ∃ u ∈ vertices, ∃ v ∈ rows u, tag u v = entry := by
  simp only [slots,List.mem_flatMap,List.mem_map]

theorem slots_nodup (tag : α → α → α × α) (rows : α → List α)
    (uniqueTag : ∀ u v p q, tag u v = tag p q → u = p ∧ v = q)
    (rowUnique : ∀ u, (rows u).Nodup) (vertices : List α) (unique : vertices.Nodup) :
    (slots tag vertices rows).Nodup := by
  induction vertices with
  | nil => simp [slots]
  | cons u rest ih =>
    obtain ⟨fresh,remaining⟩ := List.nodup_cons.mp unique
    change ((rows u).map (tag u) ++ slots tag rest rows).Nodup
    refine List.nodup_append.mpr ⟨?_,ih remaining,?_⟩
    · change List.Pairwise (fun a b => a ≠ b) ((rows u).map (tag u))
      rw [List.pairwise_map]
      apply List.Pairwise.imp _ (rowUnique u)
      exact fun distinct same => distinct (uniqueTag _ _ _ _ same).2
    · intro a atHead b inRest same
      obtain ⟨v,_,mapped⟩ := List.mem_map.mp atHead
      obtain ⟨p,inside,q,_,other⟩ := (slot_member tag rest rows b).mp inRest
      have keys := (uniqueTag u v p q (mapped.trans (same.trans other.symm))).1
      exact fresh (keys.symm ▸ inside)

theorem out_member (E : α → α → Bool) (vertices : List α) (succ : α → List α)
    (exactRows : ∀ u v, v ∈ succ u ↔ E u v = true) (u v : α) :
    (u,v) ∈ outgoing vertices succ ↔ u ∈ vertices ∧ E u v = true := by
  rw [outgoing,slot_member]
  constructor
  · rintro ⟨p,inside,q,adjacent,same⟩
    cases same
    exact ⟨inside,(exactRows u v).mp adjacent⟩
  · rintro ⟨inside,adjacent⟩
    exact ⟨u,inside,v,(exactRows u v).mpr adjacent,rfl⟩

theorem in_member (E : α → α → Bool) (vertices : List α) (pred : α → List α)
    (exactRows : ∀ u v, u ∈ pred v ↔ E u v = true) (u v : α) :
    (u,v) ∈ incoming vertices pred ↔ v ∈ vertices ∧ E u v = true := by
  rw [incoming,slot_member]
  constructor
  · rintro ⟨q,inside,p,adjacent,same⟩
    cases same
    exact ⟨inside,(exactRows u v).mp adjacent⟩
  · rintro ⟨inside,adjacent⟩
    exact ⟨v,inside,u,(exactRows u v).mpr adjacent,rfl⟩

theorem adjacency_entries (E : α → α → Bool) (vertices : List α) (succ pred : α → List α)
    (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup)
    (successor : ∀ u v, v ∈ succ u ↔ E u v = true)
    (predecessor : ∀ u v, u ∈ pred v ↔ E u v = true)
    (succUnique : ∀ u, (succ u).Nodup) (predUnique : ∀ v, (pred v).Nodup) :
    let forward := outgoing vertices succ
    let reverse := incoming vertices pred
    forward.Nodup ∧ reverse.Nodup ∧
      (∀ u v, ((u,v) ∈ forward ↔ E u v = true) ∧ ((u,v) ∈ reverse ↔ E u v = true)) ∧
      forward.length + reverse.length = 2*forward.length := by
  dsimp only
  have forward := slots_nodup (fun u v => (u,v)) succ
    (fun _ _ _ _ eq => Prod.mk.inj eq) succUnique vertices distinct
  have reverse := slots_nodup (fun v u => (u,v)) pred
    (fun _ _ _ _ eq => (Prod.mk.inj eq).symm) predUnique vertices distinct
  have edges (u v : α) : ((u,v) ∈ outgoing vertices succ ↔ E u v = true) ∧
      ((u,v) ∈ incoming vertices pred ↔ E u v = true) := by
    simp only [out_member E vertices succ successor,in_member E vertices pred predecessor,
      allVertices,true_and,and_self]
  have forward_le : (outgoing vertices succ).length ≤ (incoming vertices pred).length := by
    apply forward.length_le_of_subset
    rintro ⟨u,v⟩ present
    exact (edges u v).2.mpr ((edges u v).1.mp present)
  have reverse_le : (incoming vertices pred).length ≤ (outgoing vertices succ).length := by
    apply reverse.length_le_of_subset
    rintro ⟨u,v⟩ present
    exact (edges u v).1.mpr ((edges u v).2.mp present)
  exact ⟨forward,reverse,edges,by omega⟩

end DynamicLexBFS.OrdinaryBFSAdjacencyStorage
