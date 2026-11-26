module
public import OrdinaryBFSDeletionTraversal
public import OrdinaryBFSFirstLayerTree
public import OrdinaryBFSRowCounts

@[expose] public section

set_option autoImplicit false

/-! BFS:27. The prescan reads linked child rows using their stored sizes.
The old BFS order serves as the specification and supplies only its size
to the executing traversal. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionLinkedScan
open OrdinaryBFSState OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionTraversal
open OrdinaryBFSFirstLayerTree OrdinaryBFSParentLoop OrdinaryBFSRowCounts
open ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

def childHeap (r : α) (tree : VirtualTree.State α) (owner : α) : OwnedChildLists.Heap α :=
  if owner = r then tree.roots else tree.children

def readLinks (heap : OwnedChildLists.Heap α) (owner : α) :
    Nat → OwnedChildLists.Address α → Option (List α)
  | 0, previous =>
    if heap.next previous = OwnedChildLists.sentinel owner then some [] else none
  | fuel+1, previous =>
    match heap.next previous with
    | .inl _ => none
    | .inr (p,v) => (readLinks heap owner fuel (.inr (p,v))).map (v :: ·)

def readRow (r : α) (tree : VirtualTree.State α) (sizes : α → Nat) (owner : α) : Option (List α) :=
  readLinks (childHeap r tree owner) owner (sizes owner) (OwnedChildLists.sentinel owner)

theorem read_links (heap : OwnedChildLists.Heap α) (owner : α)
    (previous : OwnedChildLists.Address α) (row : List α)
    (path : IndexedLinks.Path heap.next previous (row.map (OwnedChildLists.member owner))
      (OwnedChildLists.sentinel owner)) :
    readLinks heap owner row.length previous = some row := by
  induction row generalizing previous with
  | nil =>
    have stops : heap.next previous = OwnedChildLists.sentinel owner := path
    simp [readLinks,stops]
  | cons v rest ih =>
    have head : heap.next previous = .inr (owner,v) := path.1
    have after := ih (OwnedChildLists.member owner v) path.2
    simp only [List.length_cons,readLinks,head]
    change (readLinks heap owner rest.length (OwnedChildLists.member owner v)).map (v :: ·) = _
    rw [after]
    rfl

theorem read_row (r : α) (tree : VirtualTree.State α) (owner : α) (sizes : α → Nat)
    (row : List α) (rep : ChildRow r tree owner row) (size : sizes owner = row.length) :
    readRow r tree sizes owner = some row := by
  have path : IndexedLinks.Path (childHeap r tree owner).next (OwnedChildLists.sentinel owner)
      (row.map (OwnedChildLists.member owner)) (OwnedChildLists.sentinel owner) := by
    by_cases root : owner = r
    · simp only [ChildRow,ite_eq_left root] at rep
      obtain ⟨rows,model,_,same⟩ := rep
      simpa only [childHeap,ite_eq_left root,same] using (model owner).2.1
    · simp only [ChildRow,ite_eq_right root] at rep
      obtain ⟨rows,model,_,same⟩ := rep
      simpa only [childHeap,ite_eq_right root,same] using (model owner).2.1
  unfold readRow
  rw [size]
  exact read_links _ owner _ row path

/-- Missing row output can occur only if the input row representation or count
is malformed. On a linked valid state every row read succeeds. -/
def linkedWalk (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (x y : α) (fuel : Nat) : Option (List (α × α)) :=
  walk (fun owner => (readRow r tree sizes owner).getD []) fuel [(x,y)]

theorem linked_walk_eq (r : α) (old : State α) (tree : VirtualTree.State α)
    (linked : Linked r old tree) (sizes : α → Nat)
    (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (fuel : Nat) :
    linkedWalk r tree sizes x y fuel = walk old.children fuel [(x,y)] := by
  have rows : (fun p => (readRow r tree sizes p).getD []) = old.children := by
    funext p
    simp [read_row r tree p sizes _ (linked.rows p) (counts p)]
  simp only [linkedWalk,rows]

theorem linked_subtree_walk (E : α → α → Bool) (r : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (x y : α) (treeEdge : old.parent y = some x) :
    ∃ visits, linkedWalk r tree sizes x y old.order.length = some visits ∧
      ∀ v, (∃ p, (p,v) ∈ visits) ↔ Below old.parent y v := by
  rw [linked_walk_eq r old tree linked sizes counts]
  exact subtree_walk E r old valid x y treeEdge

end DynamicLexBFS.OrdinaryBFSDeletionLinkedScan
