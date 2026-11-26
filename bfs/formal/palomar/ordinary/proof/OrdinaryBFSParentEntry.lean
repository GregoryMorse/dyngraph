module
public import OrdinaryBFSParentLoop
public import OrdinaryBFSInsertionWindow

@[expose] public section

set_option autoImplicit false

/-! BFS:21–22. Connect the active window to the tree/numbering invariant
at its actual initial cursor, and read a real child-list head by following
the sentinel link, including the separate real-root chain. -/
namespace DynamicLexBFS.OrdinaryBFSParentEntry
open OrdinaryBFSNumberingSweep OrdinaryBFSParentBody OrdinaryBFSParentLoop
variable {α : Type} [DecidableEq α]

def firstLink (heap : OwnedChildLists.Heap α) (owner : α) : Option α :=
  match heap.next (OwnedChildLists.sentinel owner) with
  | .inl _ => none
  | .inr entry => some entry.2

def firstChild (r : α) (s : VirtualTree.State α) (owner : α) : Option α :=
  firstLink (if owner = r then s.roots else s.children) owner

omit [DecidableEq α] in
theorem first_link (heap : OwnedChildLists.Heap α) (owner : α) (row : List α)
    (rep : IndexedLinks.Rep heap (OwnedChildLists.sentinel owner) (row.map (OwnedChildLists.member owner))) :
    firstLink heap owner = row.head? := by
  unfold firstLink
  rw [IndexedLinks.path_first _ _ _ _ rep.2.1]
  cases row <;> rfl

theorem first_child (r : α) (s : VirtualTree.State α) (owner : α) (row : List α)
    (real : ChildRow r s owner row) : firstChild r s owner = row.head? := by
  by_cases root : owner = r
  · simp only [ChildRow,ite_eq_left root] at real
    obtain ⟨rows,model,_,eq⟩ := real
    simpa only [firstChild,ite_eq_left root,eq] using first_link s.roots owner (rows owner) (model owner)
  · simp only [ChildRow,ite_eq_right root] at real
    obtain ⟨rows,model,_,eq⟩ := real
    simpa only [firstChild,ite_eq_right root,eq] using first_link s.children owner (rows owner) (model owner)

def startBody (old : OrdinaryBFSState.State α) (tree : VirtualTree.State α) (write : Nat) (x y : α) : State α :=
  ⟨tree,fromState old write,OrdinaryBFSInsertionQueues.start x y⟩

theorem start_ready (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α)
    (tree : VirtualTree.State α) (valid : OrdinaryBFSState.Valid E r old) (physical : VirtualTree.Model r tree)
    (presence : ∀ v, tree.present v = true ↔ v ∈ old.order) (k : Nat)
    (positive : 0 < k) (within : k ≤ old.order.length) (x y : α) :
    Ready r (fromState old (k+1)) (old.order.take k) (startBody old tree (k+1) x y) := by
  refine ⟨physical,begin_prefix E r old valid k within,?_,?_,?_,?_,OrdinaryBFSInsertionQueues.start_marked x y⟩
  · cases k with
    | zero => omega
    | succ j =>
      have root := valid.view.bfs.1
      cases order : old.order with
      | nil => simp [order] at root
      | cons v vs =>
        have eq : v = r := by simpa [order] using root
        simp [order,eq]
  · intro v known
    have member := (presence v).mp known
    exact ⟨old.order.idxOf v+1,by omega,by simp [startBody,fromState,valid.index v,member]⟩
  · intro v member
    exact (presence v).mpr ((List.take_sublist k old.order).subset member)
  · intro v monitored
    simp [startBody,OrdinaryBFSInsertionQueues.start] at monitored

theorem enter_active (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α)
    (tree : VirtualTree.State α) (valid : OrdinaryBFSState.Valid E r old) (physical : VirtualTree.Model r tree)
    (presence : ∀ v, tree.present v = true ↔ v ∈ old.order) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (OrdinaryBFSState.guardState old) x y = .sweep target) :
    ∃ w, OrdinaryBFSInsertionWindow.window old r x target = some w ∧
      Ready r (fromState old w.write) (old.order.take w.last) (startBody old tree w.write x y) := by
  obtain ⟨w,read,_,positive,earlier,inside,within,write,_⟩ :=
    OrdinaryBFSInsertionWindow.active_window E r old valid x y target begins
  refine ⟨w,read,?_⟩
  rw [write]
  exact start_ready E r old tree valid physical presence w.last (by omega) within x y

end DynamicLexBFS.OrdinaryBFSParentEntry
