module
public import OrdinaryBFSDeletionCleanupEntry
public import OrdinaryBFSDeletionStoppedView

@[expose] public section

set_option autoImplicit false

/-! BFS:29 and S06.deletion. The final linked certificate represents
the repaired BFS order, with surviving parents, shortest levels, ordered
child rows, both numbering directions, and exact level boundaries. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionCertificate
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionLoop OrdinaryBFSDeletionControl OrdinaryBFSDeletionBoundary
open OrdinaryBFSDeletionStoppedView OrdinaryBFSDeletionCleanupRun OrdinaryBFSDeletionCleanupNumbers
open OrdinaryBFSDeletionCompletedRows OrdinaryBFSRowCounts OrdinaryBFSInsertionOwnerRows
open OrdinaryBFSInsertionLabels OrdinaryBFSInsertionFinishLabels OrdinaryBFSSecondWindow
open ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

def representedState (r : α) (s : Body α) (ends : Array Nat) (done : List α) : State α :=
  ⟨done,VirtualTree.parent r s.tree,storedLevel s.tree,
    fun p => done.filter (fun v => decide (VirtualTree.parent r s.tree v = some p)),
    s.numbering.index,fun k => ends[k]?⟩

theorem certified_parents (G : α → α → Bool) (r : α) (done : List α) (t : VirtualTree.State α)
    (bfs : BFSOrder G r done) (labels : Labels G r done t) :
    ∀ v ∈ done, v ≠ r → ∃ p ∈ done, G p v = true ∧
      VirtualTree.parent r t v = some p ∧ storedLevel t v = storedLevel t p+1 := by
  intro v mem away
  obtain ⟨p,earliest,owner⟩ := labels.parent v mem away
  obtain ⟨d,vLevel,vMetric⟩ := labels.shortest v mem
  obtain ⟨q,k,qMetric,edge,tight⟩ := last_shortest_step G r v d away vMetric
  have qMember := (bfs.2.2.1 q).1 (Metric.walk_reachable G r qMetric.1)
  obtain ⟨dp,pLevel,pMetric⟩ := labels.shortest p earliest.1
  obtain ⟨dq,qLevel,qProof⟩ := labels.shortest q qMember
  have known := distance_determined G r q dq k qProof qMetric
  have ordered := stored_level_mono G r done t labels p q earliest.1 qMember (earliest.2.2 q qMember edge)
  simp only [storedLevel,pLevel,qLevel,Option.getD_some] at ordered
  have bounded := vMetric.2 (dp+1) (.step pMetric.1 earliest.2.1)
  refine ⟨p,earliest.1,earliest.2.1,owner,?_⟩
  simp only [storedLevel,vLevel,pLevel,Option.getD_some]
  omega

theorem cleaned_certificate (G : α → α → Bool) (r y : α) (old : State α) (tree : VirtualTree.State α)
    (scan : Scan α) (base : OrdinaryBFSNumberingSweep.Numbering α) (final : Final α) (done : List α) (depth : Nat)
    (stopped : StoppedInvariant G r y old tree scan base final done depth)
    (after : Body α) (side : Residue r old done [] after)
    (fields : ∀ v ∈ done, VirtualTree.parent r after.tree v = VirtualTree.parent r final.body.tree v ∧
      after.tree.level v = final.body.tree.level v)
    (rowsHeld : ∀ p row, OrdinaryBFSParentLoop.ChildRow r final.body.tree p row →
      (∀ v ∈ row, v ∈ done) → OrdinaryBFSParentLoop.ChildRow r after.tree p row) :
    let view := representedState r after (sealEnds final) done
    Valid G r view ∧ Linked r view after.tree ∧ (∀ p, after.sizes p = (view.children p).length) ∧
      (∀ i, 0 < i → after.numbering.read i = done[i-1]?) := by
  obtain ⟨before,bfs,ends⟩ := stopped_view G r y old tree scan base final done depth stopped
  have labels : Labels G r done after.tree := by
    refine ⟨before.root,?_,?_,?_⟩
    · intro v mem
      obtain ⟨d,lv,metric⟩ := before.shortest v mem
      exact ⟨d,(fields v mem).2.trans lv,metric⟩
    · intro v mem away
      obtain ⟨p,first,owner⟩ := before.parent v mem away
      exact ⟨p,first,(fields v mem).1.trans owner⟩
    · apply List.Pairwise.imp_of_mem _ before.sorted
      intro u v hu hv le
      simpa only [storedLevel,(fields u hu).2,(fields v hv).2] using le
  have domain (v : α) : after.tree.present v = true ↔ v ∈ done := by
    simpa using side.domain v
  have absent (v : α) (missing : v ∉ done) : after.tree.present v = false :=
    Bool.eq_false_iff.mpr (fun present => missing ((domain v).1 present))
  have noParent (v : α) (missing : v ∉ done) : VirtualTree.parent r after.tree v = none := by
    simp only [VirtualTree.parent,VirtualTree.absent_parent r after.tree side.ready.model v (absent v missing)]
  have tight := certified_parents G r done after.tree bfs labels
  have allRows (p : α) : PrefixRow r after.tree done p := by
    by_cases complete : ∃ k < depth+1, AtDistance G r p k
    · obtain ⟨k,le,metric⟩ := complete
      have previous := stopped.completed p k le metric
      have stored := rowsHeld p _ previous (fun v mem => (List.mem_filter.mp mem).1)
      have same : (done.filter (fun v => decide (VirtualTree.parent r after.tree v = some p))) =
          done.filter (fun v => decide (VirtualTree.parent r final.body.tree v = some p)) := by
        apply List.filter_congr
        intro v mem
        rw [(fields v mem).1]
      change OrdinaryBFSParentLoop.ChildRow r after.tree p (done.filter _)
      rw [same]
      exact stored
    · have noOwned (v : α) (mem : v ∈ done) : VirtualTree.parent r after.tree v ≠ some p := by
        intro owned
        have away : v ≠ r := by
          intro root
          rw [root,VirtualTree.root_normalized r after.tree side.ready.model] at owned
          cases owned
        obtain ⟨q,qMem,_,chosen,qTight⟩ := tight v mem away
        have same := Option.some.inj (chosen.symm.trans owned)
        subst q
        obtain ⟨k,atP,pMetric⟩ := labels.shortest p qMem
        obtain ⟨d,bound,vMetric⟩ := (stopped.through v).1 mem
        have atV := labels.shortest v mem
        obtain ⟨e,field,actual⟩ := atV
        have eq := distance_determined G r v e d actual vMetric
        simp only [storedLevel,field,atP,Option.getD_some] at qTight
        exact complete ⟨k,by omega,pMetric⟩
      obtain ⟨row,physical⟩ := exists_row r after.tree side.ready.model p
      have empty : row = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro v mem
        have owner := ((row_spec r after.tree side.ready.model p row physical).2 v).1 mem
        by_cases present : v ∈ done
        · exact noOwned v present owner
        · rw [noParent v present] at owner
          cases owner
      have noChildren : done.filter (fun v => decide (VirtualTree.parent r after.tree v = some p)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro v mem chosen
        exact noOwned v mem (of_decide_eq_true chosen)
      change OrdinaryBFSParentLoop.ChildRow r after.tree p (done.filter _)
      rw [noChildren,←empty]
      exact physical
  have view : ValidView G r done (VirtualTree.parent r after.tree) (storedLevel after.tree) := by
    refine ⟨bfs,VirtualTree.root_normalized r after.tree side.ready.model,?_,?_,?_,noParent,tight⟩
    · intro v mem
      obtain ⟨d,lvl,dist⟩ := labels.shortest v mem
      simpa only [storedLevel,lvl,Option.getD_some,AtDistance] using dist
    · simp only [storedLevel,side.ready.model.root_level,Option.getD_some]
    · intro i j lo hi
      have inI : i < done.length := by omega
      apply stored_level_mono G r done after.tree labels _ _
        (Relabel.position_mem done r i inI) (Relabel.position_mem done r j hi)
      simpa only [ActualDistances.position_index done r bfs.2.1 i inI,
        ActualDistances.position_index done r bfs.2.1 j hi] using lo
  have first : VirtualTree.parent r after.tree = ParentState.first G r done := by
    funext v
    by_cases isRoot : v = r
    · subst v
      simp [ParentState.first,VirtualTree.root_normalized r after.tree side.ready.model]
    · by_cases mem : v ∈ done
      · obtain ⟨p,earliest,stored⟩ := labels.parent v mem isRoot
        exact stored.trans (first_of_earliest G r done p v bfs.2.1 isRoot earliest).symm
      · rw [noParent v mem]
        cases result : ParentState.first G r done v with
        | none => rfl
        | some p =>
          obtain ⟨oldMem,arc⟩ := ArxivBFSBridge.first_edges G r v p done result
          exact (mem ((bfs.2.2.1 v).1 (.step ((bfs.2.2.1 p).2 oldMem) arc))).elim
  have sameLevels : done.map (storedLevel after.tree) = done.map (storedLevel final.body.tree) := by
    apply List.map_congr_left
    intro v mem
    rw [storedLevel,(fields v mem).2]
    rfl
  refine ⟨⟨view,first,fun _ => rfl,?_,?_⟩,⟨side.ready.model,?_,allRows⟩,?_,?_⟩
  · intro v
    change after.numbering.index v = if v ∈ done then some (done.idxOf v+1) else none
    by_cases mem : v ∈ done
    · exact (side.numbering.live v mem).trans (ite_eq_left mem).symm
    · rw [side.numbering.outside v mem,ite_eq_right mem]
      simp
  · intro k
    change (sealEnds final)[k]? = LevelEnds.endpoint (done.map (storedLevel after.tree)) k
    rw [sameLevels,ends k]
  · funext v
    by_cases mem : v ∈ done
    · obtain ⟨d,value,_⟩ := labels.shortest v mem
      simp [guardState,representedState,mem,storedLevel,value]
    · have missing := VirtualTree.absent_level r after.tree side.ready.model v (absent v mem)
      simpa [guardState,representedState,mem] using missing
  · intro p
    exact correct_read r after.tree after.sizes p _ side.ready.model side.ready.counts (allRows p)
  · intro i positive
    by_cases inside : i-1 < done.length
    · have found := side.numbering.reads (i-1) inside
      rwa [show i-1+1 = i by omega] at found
    · rw [List.getElem?_eq_none_iff.mpr (by omega)]
      have size := side.numbering.readSize
      simp only [List.length_nil,Nat.add_zero] at size
      cases read : after.numbering.read i with
      | none => rfl
      | some val =>
        have impossible := (side.numbering.dense i positive).1 (by simp [read])
        omega

end DynamicLexBFS.OrdinaryBFSDeletionCertificate
