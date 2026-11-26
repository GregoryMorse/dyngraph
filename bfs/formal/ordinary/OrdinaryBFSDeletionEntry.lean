module
public import OrdinaryBFSDeletionScan
public import OrdinaryBFSNumberingSweep

@[expose] public section

set_option autoImplicit false

/-! BFS:26–28 and S06.deletion. Guard the repair and detach the former
tree edge once the linked prescan and indexed parent window are ready. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionEntry
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSInsertionWindow
open OrdinaryBFSDeletionTraversal OrdinaryBFSDeletionScan
open OrdinaryBFSRowCounts OrdinaryBFSNumberingSweep ArxivBFSBridge
variable {α : Type} [DecidableEq α]

structure Active (α : Type) where
  scan : Scan α
  tree : VirtualTree.State α
  sizes : α → Nat
  window : Window
  numbering : Numbering α
  depth : Nat

inductive Entry (α : Type) where
  | unchanged
  | repair : Active α → Entry α

def prepare (old : State α) (r : α) (tree : VirtualTree.State α)
    (sizes : α → Nat) (x y : α) (pred : α → List α) : Option (Entry α) :=
  match tree.level x, tree.level y with
  | some depth, some _ =>
    if VirtualTree.parent r tree y = some x then do
      let scanned ← linkedScan old r tree sizes x y pred
      let w ← window old r x (depth+1)
      let cut := (VirtualEdges.removeEdge r tree x y).1
      return .repair ⟨scanned,cut,moveCounts sizes (some x) none,w,fromState old w.write,depth+1⟩
    else some .unchanged
  | _, _ => some .unchanged

theorem absent_guard (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (pred : α → List α) (notTree : old.parent y ≠ some x) :
    prepare old r tree sizes x y pred = some .unchanged ∧
      Valid (Dynamic.update false E x y) r old ∧ Linked r old tree := by
  have parent : VirtualTree.parent r tree y = old.parent y :=
    congrArg (fun fields : AuxFields.State α => fields.parent y) (linked_fields E r old tree valid linked)
  refine ⟨?_,delete_non_tree E r x y old valid notTree,linked⟩
  simp only [prepare,parent]
  cases tree.level x <;> cases tree.level y <;> simp [notTree]

theorem detach_counts (r x y : α) (tree : VirtualTree.State α)
    (model : VirtualTree.Model r tree) (sizes : α → Nat) (counts : Correct r tree sizes)
    (edge : VirtualTree.parent r tree y = some x) :
    let cut := VirtualEdges.removeEdge r tree x y
    VirtualTree.Model r cut.1 ∧
      VirtualTree.parent r cut.1 = OwnedChildOwners.writeParent (VirtualTree.parent r tree) y none ∧
      cut.1.level = tree.level ∧ cut.1.present = tree.present ∧ cut.2 ≤ 13 ∧
      Correct r cut.1 (moveCounts sizes (some x) none) := by
  let cut := VirtualEdges.removeEdge r tree x y
  obtain ⟨newModel,parents,levels,present,cost⟩ := VirtualEdges.remove_correct_cost r tree x y model edge
  have gone : VirtualTree.parent r cut.1 y = none := by
    rw [parents]
    simp [OwnedChildOwners.writeParent]
  have frame (v : α) (different : v ≠ y) : VirtualTree.parent r cut.1 v = VirtualTree.parent r tree v := by
    rw [parents]
    simp [OwnedChildOwners.writeParent,different]
  have counted := counts_moved r tree cut.1 sizes y model newModel counts frame
  rw [edge,gone] at counted
  exact ⟨newModel,parents,levels,present,cost,counted⟩

theorem active_guard (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (treeEdge : old.parent y = some x) :
    ∃ out, prepare old r tree sizes x y pred = some (.repair out) ∧
      linkedScan old r tree sizes x y pred = some out.scan ∧
      VirtualTree.Model r out.tree ∧ Correct r out.tree out.sizes ∧
      VirtualTree.parent r out.tree =
        OwnedChildOwners.writeParent (VirtualTree.parent r tree) y none ∧
      out.tree.level = tree.level ∧ out.tree.present = tree.present ∧
      out.depth = old.level x + 1 ∧ 0 < out.window.first ∧
      out.window.first ≤ out.window.last ∧ out.window.last ≤ old.order.length ∧
      out.window.write = out.window.last + 1 ∧
      out.numbering = fromState old out.window.write := by
  have inY := parent_member E r old valid x y treeEdge
  have notRoot : y ≠ r := by
    intro same
    rw [same,valid.view.root_parent] at treeEdge
    cases treeEdge
  have inX := (earlier_parent E r old valid y x inY notRoot treeEdge).1
  have xDepth : tree.level x = some (old.level x) := by simp [linked.levels,guardState,inX]
  have yDepth : tree.level y = some (old.level y) := by simp [linked.levels,guardState,inY]
  have parent : VirtualTree.parent r tree y = some x :=
    (congrArg (fun fields : AuxFields.State α => fields.parent y) (linked_fields E r old tree valid linked)).trans treeEdge
  have oldCounts : Correct r tree sizes := fun p => ⟨old.children p,linked.rows p,counts p⟩
  obtain ⟨scan,scanned,_,_,_,_⟩ := linked_scan_correct E r x y old valid tree linked sizes counts treeEdge pred rows
  obtain ⟨w,windowReady,positive,order,upper,writes,_⟩ := parent_window E r old valid x inX
  obtain ⟨model,parents,levels,present,_,counted⟩ := detach_counts r x y tree linked.model sizes oldCounts parent
  refine ⟨⟨scan,(VirtualEdges.removeEdge r tree x y).1,moveCounts sizes (some x) none,
      w,fromState old w.write,old.level x+1⟩,?_,scanned,model,counted,parents,levels,present,
      rfl,positive,order,upper,writes,rfl⟩
  simp [prepare,xDepth,yDepth,parent,scanned,windowReady]

end DynamicLexBFS.OrdinaryBFSDeletionEntry
