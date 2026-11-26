module
public import OrdinaryBFSDeletionLayerOrder
public import OrdinaryBFSDeletionCandidateEdges
public import OrdinaryBFSInsertionLabels

@[expose] public section

set_option autoImplicit false

/-! BFS:28. Composition for one executing repair window. The linked
prescan supplies the exact candidate predicate. A physical row that
has yet to be processed is an ordered sublist of its original row. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionWindowSemantics
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionFirstHit
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionCandidateEdges OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionLayerCoverage OrdinaryBFSDeletionLayerParents OrdinaryBFSDeletionLayerOrder
open OrdinaryBFSDeletionWindowRows OrdinaryBFSDeletionWindowOrder OrdinaryBFSDeletionRepairWindow
open OrdinaryBFSDeletionRepairState OrdinaryBFSNumberingSweep OrdinaryBFSFirstLayerParents
open OrdinaryBFSInsertionLabels OrdinaryBFSInsertionOwnerRows ArxivBFSBridge Completion
open OrdinaryBFSParentLoop
variable {α : Type} [DecidableEq α]

theorem window_parent_order (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (s : Body α) (base : Numbering α) (done : List α) (i fuel depth : Nat)
    (facts : LayerFacts (Dynamic.update false E x y) r y old s done i fuel depth)
    (numbered : Prefix base s.numbering done) (prior : done.Pairwise (OutsideOrder old y))
    (positive : 0 < i) (beforeWrite : i+fuel ≤ s.numbering.next)
    (scope : ∀ v, Below old.parent y v ↔ scan.monitor v = true ∨ scan.unreachable v = true)
    (targets : ∀ p v, v ∈ scan.candidates p → Below old.parent y v)
    (ready : TreeReady r s) (pending : Pending scan s)
    (offered : ∀ p v, v ∈ scan.candidates p → v ≠ r ∧ p ≠ v ∧ s.tree.present v = true)
    (owners : ∀ j, i ≤ j → j < i+fuel → ∃ p, s.numbering.read j = some p ∧ s.tree.present p = true)
    (row : α → List α) (physical : ∀ p, ChildRow r s.tree p (row p))
    (rowSub : ∀ p, OwnerInWindow s i fuel p → (row p).Sublist (old.children p))
    (out : Result α) (returned : runWindow r (depth+1) scan fuel i s = some out) :
    (done ++ out.written).Pairwise (OutsideOrder old y) ∧
    (∀ v ∈ out.written, ∃ p, VirtualTree.parent r out.body.tree v = some p ∧
      Earliest (Dynamic.update false E x y) (done ++ out.written) p v) ∧
    (∀ p, ¬ OwnerInWindow s i fuel p → ∃ sub,
      ChildRow r out.body.tree p sub ∧ sub.Sublist (row p)) := by
  have distinct (a b : Nat) (p : α) (lo : i ≤ a) (diff : a < b) (hi : b < i+fuel)
      (readA : s.numbering.read a = some p) (readB : s.numbering.read b = some p) : False := by
    have rankA := (prefix_read_rank base s.numbering done numbered a p (by omega) (by omega) readA).2
    have rankB := (prefix_read_rank base s.numbering done numbered b p (by omega) (by omega) readB).2
    omega
  have rowOrder (p : α) (owns : OwnerInWindow s i fuel p) :
      (row p).Pairwise (fun u v => old.order.idxOf u < old.order.idxOf v) := by
    have sorted : old.order.Pairwise (fun u v => old.order.idxOf u < old.order.idxOf v) := by
      apply List.pairwise_iff_getElem.mpr
      intro a b aLt bLt before
      simpa only [valid.view.bfs.2.1.idxOf_getElem a aLt,valid.view.bfs.2.1.idxOf_getElem b bLt]
        using before
    have sub := rowSub p owns
    rw [valid.childLists p] at sub
    exact sorted.sublist (sub.trans List.filter_sublist)
  have layer := (later_window_complete E r x y old valid tree linked sizes counts pred edges cut scan
    scanned s done i fuel depth facts scope targets ready pending offered owners beforeWrite out returned).1
  obtain ⟨indexed,untouched⟩ := indexed_owner_order r (depth+1) scan (Below old.parent y) scope targets
    fuel i s ready pending offered owners beforeWrite distinct row physical old.order.idxOf rowOrder out returned
  have witnesses (v : α) (mem : v ∈ out.written) := layer_first_parent E r x y old valid scan s base
    done i fuel depth out v facts numbered prior positive beforeWrite
    (fun p metric => reached_owner_candidates E r x y old valid tree linked sizes counts cut pred
      edges scan scanned p v (Metric.walk_reachable _ r metric.1)) ((layer v).1 mem)
    ((run_window_first_hit r (depth+1) scan (Below old.parent y) scope targets fuel i s ready pending
      offered owners beforeWrite out returned v).2 mem)
  refine ⟨extend_outside_order E r x y old valid s base done i fuel depth out facts numbered prior
    positive beforeWrite (fun v => (layer v).1) indexed witnesses,?_,untouched⟩
  intro v mem
  obtain ⟨_,p,_,_,_,parent,earliest,_⟩ := witnesses v mem
  exact ⟨p,parent,earliest_append _ done out.written p v earliest⟩

end DynamicLexBFS.OrdinaryBFSDeletionWindowSemantics
