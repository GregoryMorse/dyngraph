module
public import OrdinaryBFSGraphEdit

@[expose] public section

set_option autoImplicit false

/-! BFS:37 and S06.histories. The array and dictionary frame of the two
actual graph-index writes, independently of certificate repair. -/
namespace DynamicLexBFS.OrdinaryBFSAdjacencyFrame
open OwnedChildLists OrdinaryBFSIndexedCandidateRows OrdinaryBFSAdjacencyEdit OrdinaryBFSGraphEdit
variable {α : Type} [DecidableEq α]

def linkWrites (insert : Bool) (s : Index α) (p v : α) : List (Address α) :=
  if insert then
    if s.seen (p,v) then [] else [s.links.prev (sentinel p),member p v,sentinel p]
  else
    if s.seen (p,v) then [s.links.prev (member p v),s.links.next (member p v),member p v] else []

omit [DecidableEq α] in
theorem link_writes_size (insert : Bool) (s : Index α) (p v : α) :
    (linkWrites insert s p v).length ≤ 3 := by
  cases insert <;> cases seen : s.seen (p,v) <;> simp [linkWrites,seen]

theorem indexed_link_frame (insert : Bool) (s : Index α) (p v : α)
    (a : Address α) (outside : a ∉ linkWrites insert s p v) :
    let result := (editIndexed insert s p v).1
    result.links.next a = s.links.next a ∧ result.links.prev a = s.links.prev a := by
  cases seen : s.seen (p,v) <;> cases insert
  · simp [editIndexed,eraseIndexed,seen]
  · simp [linkWrites,seen] at outside
    obtain ⟨left,fresh,head⟩ := outside
    simp [editIndexed,add,seen,append,IndexedLinks.insert_run,IndexedLinks.insertBeforeState,
      IndexedLinks.write,left,fresh,head]
  · simp [linkWrites,seen] at outside
    obtain ⟨left,right,removed⟩ := outside
    simp [editIndexed,eraseIndexed,seen,OwnedChildRelease.remove,OwnedChildLists.remove,
      IndexedLinks.unlink_run,IndexedLinks.unlinkState,IndexedLinks.initList,IndexedLinks.run,
      IndexedLinks.setField,IndexedLinks.write,left,right,removed]
  · simp [editIndexed,add,seen]

theorem indexed_membership_frame (insert : Bool) (s : Index α) (p v : α)
    (key : α × α) (away : key ≠ (p,v)) :
    (editIndexed insert s p v).1.seen key = s.seen key := by
  cases insert <;> cases seen : s.seen (p,v) <;>
    simp [editIndexed,add,eraseIndexed,seen,away]

theorem indexed_size_frame (insert : Bool) (s : Index α) (p v q : α) (away : q ≠ p) :
    (editIndexed insert s p v).1.sizes q = s.sizes q := by
  cases insert <;> cases seen : s.seen (p,v) <;>
    simp [editIndexed,add,eraseIndexed,seen,away]

theorem edit_frames (insert : Bool) (s : GraphIndex α) (x y : α) :
    let result := (edit insert s x y).1
    (∀ a ∉ linkWrites insert s.successor x y,
      result.successor.links.next a = s.successor.links.next a ∧
      result.successor.links.prev a = s.successor.links.prev a) ∧
    (∀ a ∉ linkWrites insert s.predecessor y x,
      result.predecessor.links.next a = s.predecessor.links.next a ∧
      result.predecessor.links.prev a = s.predecessor.links.prev a) ∧
    (∀ key, key ≠ (x,y) → result.successor.seen key = s.successor.seen key) ∧
    (∀ key, key ≠ (y,x) → result.predecessor.seen key = s.predecessor.seen key) ∧
    (∀ q, q ≠ x → result.successor.sizes q = s.successor.sizes q) ∧
    (∀ q, q ≠ y → result.predecessor.sizes q = s.predecessor.sizes q) :=
  ⟨indexed_link_frame insert s.successor x y,indexed_link_frame insert s.predecessor y x,
    indexed_membership_frame insert s.successor x y,indexed_membership_frame insert s.predecessor y x,
    indexed_size_frame insert s.successor x y,indexed_size_frame insert s.predecessor y x⟩

end DynamicLexBFS.OrdinaryBFSAdjacencyFrame
