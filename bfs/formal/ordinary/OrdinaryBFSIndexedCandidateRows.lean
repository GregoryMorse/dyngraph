module
public import OrdinaryBFSDeletionCandidateTable
public import OwnedChildLists

@[expose] public section

set_option autoImplicit false

/-! BFS:revised:accounting. Deletion candidate rows use pair keys and
linked rows in the unit-dictionary model. A new pair is appended with
five link operations. Its membership and row size use four map operations. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedCandidateRows
open OrdinaryBFSDeletionCandidateTable
variable {α : Type} [DecidableEq α]

structure Index (α : Type) where
  links : OwnedChildLists.Heap α
  seen : α × α → Bool
  sizes : α → Nat

structure Represents (s : Index α) (rows : α → List α) : Prop where
  rows_linked : OwnedChildLists.Model s.links rows
  membership : ∀ p v, s.seen (p,v) = true ↔ v ∈ rows p
  lengths : ∀ p, s.sizes p = (rows p).length

omit [DecidableEq α] in
def empty : Index α :=
  ⟨OwnedChildLists.empty,fun _ => false,fun _ => 0⟩

omit [DecidableEq α] in
theorem empty_represents : Represents (empty : Index α) (fun _ => []) := by
  exact ⟨OwnedChildLists.empty_model,by simp [empty],fun _ => rfl⟩

def add (s : Index α) (p v : α) : Index α × Nat :=
  if s.seen (p,v) then (s,1) else
    let linked := OwnedChildLists.append s.links p v
    (⟨linked.1,fun pair => if pair = (p,v) then true else s.seen pair,
      fun owner => if owner = p then s.sizes p+1 else s.sizes owner⟩,linked.2+4)

theorem add_correct_cost (s : Index α) (rows : α → List α) (p v : α)
    (before : Represents s rows) :
    Represents (add s p v).1 (addCandidate rows p v) ∧
      (add s p v).2 = if s.seen (p,v) then 1 else 9 := by
  cases present : s.seen (p,v) with
  | true =>
    have existsInRow := (before.membership p v).1 present
    have same : addCandidate rows p v = rows := by
      funext owner
      by_cases same : owner = p
      · subst owner
        simp [addCandidate,existsInRow]
      · simp [addCandidate,same]
    simpa [add,present,same] using before
  | false =>
    have fresh : v ∉ rows p := fun onRow => by
      have seen := (before.membership p v).2 onRow
      rw [present] at seen
      cases seen
    have changeRow : addCandidate rows p v = OwnedChildLists.writeRow rows p (rows p ++ [v]) := by
      funext owner
      by_cases same : owner = p
      · subst owner
        simp [addCandidate,OwnedChildLists.writeRow,fresh]
      · simp [addCandidate,OwnedChildLists.writeRow,same]
    obtain ⟨links,operations⟩ := OwnedChildLists.append_correct_cost s.links rows p v before.rows_linked fresh
    rw [changeRow]
    refine ⟨⟨by simpa [add,present] using links,?_,?_⟩,by simp [add,present,operations]⟩
    · intro owner z
      by_cases ownerEq : owner = p
      · subst owner
        by_cases valueEq : z = v
        · subst z
          simp [add,present,OwnedChildLists.writeRow]
        · simp [add,present,OwnedChildLists.writeRow,valueEq,before.membership]
      · simp [add,present,OwnedChildLists.writeRow,ownerEq,before.membership]
    · intro owner
      by_cases same : owner = p
      · subst owner
        simp [add,present,OwnedChildLists.writeRow,before.lengths]
      · simp [add,present,OwnedChildLists.writeRow,same,before.lengths]

def readLinks (heap : OwnedChildLists.Heap α) (owner : α) :
    Nat → OwnedChildLists.Address α → Option (List α × Nat)
  | 0, previous =>
    if heap.next previous = OwnedChildLists.sentinel owner then some ([],1) else none
  | fuel+1, previous =>
    match heap.next previous with
    | .inl _ => none
    | .inr (p,v) => (readLinks heap owner fuel (.inr (p,v))).map fun tail =>
        (v :: tail.1,tail.2+1)

theorem read_path (heap : OwnedChildLists.Heap α) (owner : α) (previous : OwnedChildLists.Address α)
    (row : List α) (path : IndexedLinks.Path heap.next previous (row.map (OwnedChildLists.member owner))
      (OwnedChildLists.sentinel owner)) :
    readLinks heap owner row.length previous = some (row,row.length+1) := by
  induction row generalizing previous with
  | nil =>
    have stops : heap.next previous = OwnedChildLists.sentinel owner := path
    simp [readLinks,stops]
  | cons v rest ih =>
    have head : heap.next previous = .inr (owner,v) := path.1
    have tail := ih (OwnedChildLists.member owner v) path.2
    simp only [List.length_cons,readLinks,head]
    change (readLinks heap owner rest.length (OwnedChildLists.member owner v)).map
      (fun tail => (v :: tail.1,tail.2+1)) = _
    rw [tail]
    rfl

def read (s : Index α) (owner : α) : Option (List α × Nat) :=
  (readLinks s.links owner (s.sizes owner) (OwnedChildLists.sentinel owner)).map fun tail =>
    (tail.1,tail.2+1)

theorem read_correct_cost (s : Index α) (rows : α → List α) (owner : α)
    (model : Represents s rows) : read s owner = some (rows owner,(rows owner).length+2) := by
  unfold read
  rw [model.lengths owner,read_path _ owner _ _ (model.rows_linked owner).2.1]
  rfl

end DynamicLexBFS.OrdinaryBFSIndexedCandidateRows
