module
public import OrdinaryBFSDeletionFirstState
public import OrdinaryBFSDeletionWindowRows
public import OrdinaryBFSInsertionFirstRows

@[expose] public section

set_option autoImplicit false

/-! BFS:28. Every completed owner in the actual first repaired prefix
has its exact ordered linked child row. Earlier rows survive the cut
and repair, and the current owner layer stores the emitted blocks. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionFirstRows
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSInsertionWindow
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionFirstWindow
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionScan OrdinaryBFSDeletionFirstState
open OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionWindowRows OrdinaryBFSDeletionFirstHit
open OrdinaryBFSDeletionRepairState OrdinaryBFSInsertionOwnerRows OrdinaryBFSParentLoop
open OrdinaryBFSPostTailRows OrdinaryBFSInsertionFirstRows OrdinaryBFSCountedRowFrame
open VirtualOrderedEdges OwnedChildOrder
variable {α : Type} [DecidableEq α]

theorem prepared_tree (old : State α) (r x y : α) (tree : VirtualTree.State α)
    (sizes : α → Nat) (pred : α → List α) (start : Active α)
    (entered : prepare old r tree sizes x y pred = some (.repair start)) :
    start.tree = (VirtualEdges.removeEdge r tree x y).1 := by
  cases depthX : tree.level x with
  | none => simp [prepare,depthX] at entered
  | some depth =>
    cases depthY : tree.level y with
    | none => simp [prepare,depthX,depthY] at entered
    | some d =>
      by_cases edge : VirtualTree.parent r tree y = some x
      · cases scan : linkedScan old r tree sizes x y pred with
        | none => simp [prepare,depthX,depthY,edge,scan] at entered
        | some scanned =>
          cases ends : window old r x (depth+1) with
          | none => simp [prepare,depthX,depthY,edge,scan,ends] at entered
          | some w =>
            have shaped : some (Entry.repair ⟨scanned,(VirtualEdges.removeEdge r tree x y).1,
                OrdinaryBFSRowCounts.moveCounts sizes (some x) none,w,
                OrdinaryBFSNumberingSweep.fromState old w.write,depth+1⟩) = some (Entry.repair start) := by
              simpa [prepare,depthX,depthY,edge,scan,ends] using entered
            exact (congrArg Active.tree (Entry.repair.inj (Option.some.inj shaped))).symm
      · simp [prepare,depthX,depthY,edge] at entered

theorem before_cut_row (E : α → α → Bool) (r x y p : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree) (edge : old.parent y = some x)
    (different : p ≠ x) :
    ChildRow r (VirtualEdges.removeEdge r tree x y).1 p (old.children p) := by
  have oldParent : VirtualTree.parent r tree y = some x :=
    (congrArg (fun f : AuxFields.State α => f.parent y) (linked_fields E r old tree valid linked)).trans edge
  obtain ⟨before,physical,rows⟩ := read_frame r tree linked.model old.children linked.rows
  have cut := VirtualOrderedEdges.remove_edge r tree before x y linked.model physical oldParent
  have model := (VirtualEdges.remove_correct_cost r tree x y linked.model oldParent).1
  have row := write_rows r (VirtualEdges.removeEdge r tree x y).1 model (before.detach r x y) cut p
  rw [show (before.detach r x y).real r p = old.children p by
    rw [show (before.detach r x y).real r p = eraseAt (before.real r) x y p from
      congrFun (detach_real r before x y) p]
    simp [eraseAt,OwnedChildLists.writeRow,different,rows]] at row
  exact row

theorem first_completed_rows (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) :
    ∃ start out, firstRepair old r tree sizes x y pred = some (.running start out) ∧
      ∀ p ∈ old.order.take start.window.last,
        PrefixRow r out.body.tree (old.order.take start.window.last ++ out.written) p := by
  obtain ⟨start,out,first,facts,ready,_,numbered,_,_,_,_⟩ :=
    first_joint_state E r x y old valid tree linked sizes counts pred rows edge
  obtain ⟨entered,returned⟩ := first_components old r x y tree sizes pred start out first
  have cut := prepared_tree old r x y tree sizes pred start entered
  obtain ⟨pending,offered,owners,before,distinct⟩ := first_parameters E r x y old valid pred start facts edge
  have targets (p v : α) (member : v ∈ start.scan.candidates p) : Below old.parent y v :=
    ((facts.listed p v).1 member).1
  let i := start.window.first
  let fuel := start.window.last+1-i
  let body := initialBody start
  let retained := old.order.take start.window.last
  obtain ⟨built,preserved,_⟩ := run_window_rows r start.depth start.scan (Below old.parent y) facts.partition targets
    fuel i body facts.ready pending offered owners before distinct out returned
  refine ⟨start,out,first,?_⟩
  intro p present
  have owner := (prefix_window E r x y old valid pred start facts p).1 present
  by_cases active : old.level p = old.level x
  · have pendingOwner : OwnerInWindow body i fuel p :=
      (owner_window E r x y old valid pred start facts p).2 ⟨owner.1,active⟩
    have noChild : retained.filter (fun v => decide (VirtualTree.parent r out.body.tree v = some p)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v retainedV
      have ownerDepth := ((prefix_window E r x y old valid pred start facts v).1 retainedV).2
      have outside : ¬ Below old.parent y v := fun mem => by
        have below := subtree_depth E r x y v old valid edge mem
        omega
      have stable := (run_window_first_hit r start.depth start.scan (Below old.parent y) facts.partition targets
        fuel i body facts.ready pending offered owners before out returned v).1 (.inr outside)
      obtain ⟨j,lo,hi,read⟩ := pendingOwner
      have different := (first_frozen E r x y old valid pred start facts edge v retainedV).2 j p lo hi read
      rw [stable]
      intro found
      exact different (of_decide_eq_true found)
    change ChildRow r out.body.tree p ((retained ++ out.written).filter _)
    rw [List.filter_append,noChild,List.nil_append]
    exact built p pendingOwner
  · have pNotX : p ≠ x := fun same => active (congrArg old.level same)
    have oldRow : ChildRow r body.tree p (old.children p) := by
      change ChildRow r start.tree p (old.children p)
      rw [cut]
      exact before_cut_row E r x y p old valid tree linked edge pNotX
    have childInCut (v : α) (mem : v ∈ old.children p) : v ∈ retained := by
      obtain ⟨inOld,_,depth⟩ := OrdinaryBFSInitialParent.child_depth E r old valid p v mem
      have bound := owner.2
      exact (prefix_window E r x y old valid pred start facts v).2 ⟨inOld,by omega⟩
    have closed : ¬ OwnerInWindow body i fuel p :=
      fun inWindow => active ((owner_window E r x y old valid pred start facts p).1 inWindow).2
    have finalRow := preserved p (old.children p) oldRow (fun v member affected => by
      have early := ((prefix_window E r x y old valid pred start facts v).1 (childInCut v member)).2
      have late := subtree_depth E r x y v old valid edge affected
      omega) closed
    have oldSorted : old.order.Pairwise (fun a b => old.order.idxOf a < old.order.idxOf b) := by
      apply List.pairwise_iff_getElem.mpr
      intro a b ha hb earlier
      simpa only [valid.view.bfs.2.1.idxOf_getElem a ha,valid.view.bfs.2.1.idxOf_getElem b hb] using earlier
    have sortedRow : (old.children p).Pairwise (fun a b => old.order.idxOf a < old.order.idxOf b) := by
      rw [valid.childLists p]
      exact oldSorted.sublist List.filter_sublist
    have sublist : (old.children p).Sublist retained := by
      exact sublist_of_ordered_subset old.order.idxOf _ _ sortedRow
        (oldSorted.sublist (List.take_sublist _ _)) (fun _ mem => childInCut _ mem)
    have subset := sublist.trans (List.sublist_append_left retained out.written)
    have equal := retained_filter r out.body.tree p (retained ++ out.written) (old.children p)
      ready.model finalRow numbered.unique subset
    change ChildRow r out.body.tree p ((retained ++ out.written).filter _)
    rw [←equal]
    exact finalRow

end DynamicLexBFS.OrdinaryBFSDeletionFirstRows
