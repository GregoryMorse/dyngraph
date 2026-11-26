module
public import OrdinaryBFSLiveSweepAlign
public import OrdinaryBFSCountedRowFrame
public import OrdinaryBFSInsertionOwnerRows

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. One actual counted dispatch advances the sweep cut.
The remaining linked rows lose exactly the vertices just emitted,
while their order and the pending keys of current owners are preserved. -/
namespace DynamicLexBFS.OrdinaryBFSLiveSweepStep
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents OrdinaryBFSFrontierPriority
open OrdinaryBFSFastAlignment OrdinaryBFSInsertionQueues OrdinaryBFSParentLoop OrdinaryBFSNumberingSweep
open OrdinaryBFSLiveSweepRows OrdinaryBFSLiveSweepAlign OrdinaryBFSCountedRowFrame
open OrdinaryBFSRowCounts OrdinaryBFSCountedParent OrdinaryBFSMixedParent OrdinaryBFSMixedChildren
open OrdinaryBFSPostTailRows OrdinaryBFSInitialParent VirtualOrderedEdges
open OrdinaryBFSSecondWindow
open OrdinaryBFSInsertionOwnerRows OrdinaryBFSHeadEffects
variable {α : Type} [DecidableEq α]

theorem advance_owner (E : α → α → Bool) (succ : α → List α) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (lvl i baseNext : Nat) (baseOrder layer scans emitted : List α)
    (start s : OrdinaryBFSParentBody.State α) (sizes : α → Nat) (p : α)
    (pMem : p ∈ layer) (pRank : layer.idxOf p = i) (positive : 0 < lvl)
    (entry : SweepEntry (Dynamic.update true E x y) r old lvl baseOrder layer scans start)
    (cut : BeforeOwner (Dynamic.update true E x y) r old lvl baseOrder layer emitted i start s)
    (ready : OrdinaryBFSParentBody.Ready r (fromState old baseNext) (baseOrder ++ emitted) s)
    (counts : Correct r s.tree sizes)
    (levels : ∀ q ∈ layer, s.tree.level q = some lvl) :
    let row := retained old p (baseOrder ++ emitted)
    let entries := row ++ bucket s.queues.here p
    ∃ out, runCountedParent succ r p (lvl+1) s sizes = some out ∧
      OrdinaryBFSParentBody.Ready r (fromState old baseNext) (baseOrder ++ (emitted ++ entries))
        out.cursor.body.state ∧ Correct r out.cursor.body.state.tree out.sizes ∧
      (∀ q ∈ layer, out.cursor.body.state.tree.level q = some lvl) ∧
      BeforeOwner (Dynamic.update true E x y) r old lvl baseOrder layer (emitted ++ entries) (i+1)
        start out.cursor.body.state ∧
      (∀ v ∈ entries, Earliest (Dynamic.update true E x y) layer p v ∧
        VirtualTree.parent r out.cursor.body.state.tree v = some p ∧ out.cursor.body.state.tree.level v = some (lvl+1)) ∧
      Writes succ r (lvl+1) (fromState old baseNext) (baseOrder ++ emitted) entries
        (scanList s p entries) s out.cursor.body.state ∧
      out.cursor.body.adjacencyVisits = ((scanList s p entries).map (fun v => (succ v).length)).sum ∧
      (∀ v, v ∈ scanList s p entries ↔ v ∈ entries ∧ start.queues.exclude v = true) ∧
      (∀ q, q = p ∨ PrefixRow r s.tree (baseOrder ++ emitted) q →
        PrefixRow r out.cursor.body.state.tree (baseOrder ++ (emitted ++ entries)) q) := by
  let G := Dynamic.update true E x y
  let base := fromState old baseNext
  let row := retained old p (baseOrder ++ emitted)
  let entries := row ++ bucket s.queues.here p
  have pRoot : p ≠ r := by
    intro same
    subst p
    have zero := ((entry.owners r).mp pMem).2 0 .root
    omega
  have inBase (q : α) (member : q ∈ layer) : q ∈ baseOrder :=
    (entry.through q).mpr ⟨lvl,Nat.le_refl _,(entry.owners q).mp member⟩
  have here := cut.rows p pMem (Nat.le_of_eq pRank.symm)
  have pLevel : (s.tree.level p).getD 0+1 = lvl+1 := by rw [levels p pMem]; rfl
  have exactAt := owner_entries E r old h x y lvl i baseOrder layer scans emitted start s p pMem pRank entry cut
  obtain ⟨distinct,modes⟩ := dispatch_rows_valid E r old h x y lvl i baseOrder layer scans emitted
    start s p pMem pRank pRoot entry cut ready.written.unique
  have aligned := sweep_fast_alignment E r old h x y lvl i baseNext baseOrder layer scans emitted start s
    p pMem pRank entry cut ready.written
  obtain ⟨out,run,live,nextReady,newCounts,labels,trace,visits,_,_⟩ :=
    counted_mixed_parent succ r p (lvl+1) base (baseOrder ++ emitted) row s sizes ready
      (List.mem_append_left _ (inBase p pMem)) pRoot pLevel here counts distinct aligned modes
  let after := out.cursor.body.state
  have disjoint (v : α) (member : v ∈ baseOrder ++ emitted) : v ∉ entries := by
    intro hit
    obtain ⟨distance,chosen⟩ := (exactAt v).mp hit
    exact (owner_unwritten G r old lvl i baseOrder layer scans emitted start s entry cut p v pRank distance chosen) member
  have untouched (v : α) (absent : v ∉ entries) := unvisited_fields succ r (lvl+1) base
    (baseOrder ++ emitted) entries (scanList s p entries) s after trace v absent
  have frame := writes_frame succ r (lvl+1) base (baseOrder ++ emitted) entries (scanList s p entries) s after trace
  obtain ⟨direct,dr,_⟩ := ready.tree.children
  obtain ⟨rootRows,rr,_⟩ := ready.tree.roots
  let allRows : Rows α := ⟨direct,rootRows⟩
  have represented : Represented s.tree allRows := ⟨dr,rr⟩
  let needs := fun q => (q ∈ layer ∧ i ≤ layer.idxOf q) ∨ ∃ d, lvl < d ∧ AtDistance G r q d
  letI : DecidablePred needs := fun q => Classical.propDecidable (needs q)
  let before := fun q => if needs q then retained old q (baseOrder ++ emitted) else allRows.real r q
  have allPhysical (q : α) : ChildRow r s.tree q (before q) := by
    by_cases active : needs q
    · rw [show before q = retained old q (baseOrder ++ emitted) by simp [before,active]]
      rcases active with ⟨member,rank⟩ | ⟨d,later,metric⟩
      · exact cut.rows q member rank
      · exact cut.futureRows q d later metric
    · simpa only [before,ite_eq_right active] using write_rows r s.tree ready.tree allRows represented q
  have rowFrame := (live_row_frame succ r base (baseOrder ++ emitted) s p (lvl+1) row (sizes p)
    out.cursor before allPhysical ready (List.mem_append_left _ (inBase p pMem)) here
    (correct_read r s.tree sizes p row ready.tree counts here) distinct live nextReady.tree).1
  have atOwner : before p = row := by simp [before,needs,pMem,pRank,row]
  have offered (v : α) (mem : v ∈ bucket s.queues.here p) :
      VirtualTree.parent r s.tree v ≠ some p ∧ s.queues.monitor v = false := by
    cases modes v (List.mem_append_right _ mem) with
    | retain _ _ notQueued _ => exact False.elim (notQueued mem)
    | scan kind _ =>
      rw [Kind,ite_eq_left mem] at kind
      exact ⟨fun parent => kind.1 ((VirtualTree.raw_nonroot r s.tree v p pRoot).mp parent),kind.2⟩
  have physicalOwner : ChildRow r after.tree p entries := by
    have result := live_owner_row succ r base (baseOrder ++ emitted) s p (lvl+1) (sizes p) out.cursor before
      allPhysical ready (List.mem_append_left _ (inBase p pMem))
      (by rw [atOwner]; exact correct_read r s.tree sizes p row ready.tree counts here)
      (by simpa only [atOwner] using distinct) offered live nextReady.tree
    simpa only [atOwner] using result
  have remaining (q : α) (other : q ≠ p) (active : needs q) :
      ChildRow r after.tree q (retained old q (baseOrder ++ (emitted ++ entries))) := by
    have physical := rowFrame q other
    simp only [before,ite_eq_left active] at physical
    suffices exactRow :
        ((retained old q (baseOrder ++ emitted)).filter
          (fun v => decide (VirtualTree.parent r after.tree v = some q))) =
          retained old q (baseOrder ++ (emitted ++ entries)) by
      rw [←exactRow]
      exact physical
    simp only [retained,List.filter_filter]
    apply List.filter_congr
    intro v oldChild
    by_cases prior : v ∈ baseOrder ++ emitted
    · have still : v ∈ baseOrder ++ (emitted ++ entries) := by
        rw [←List.append_assoc]
        exact List.mem_append_left _ prior
      simp only [decide_eq_false (fun absent : v ∉ baseOrder ++ emitted => absent prior),
        decide_eq_false (fun absent : v ∉ baseOrder ++ (emitted ++ entries) => absent still),
        Bool.and_false]
    · by_cases here : v ∈ entries
      · have parent := (labels v here).1
        have noLonger : VirtualTree.parent r after.tree v ≠ some q := by
          rw [parent]
          exact fun eq => other (Option.some.inj eq).symm
        have now : v ∈ baseOrder ++ (emitted ++ entries) := by
          rw [←List.append_assoc]
          exact List.mem_append_right _ here
        simp only [decide_eq_true prior,decide_eq_false noLonger,
          decide_eq_false (fun absent : v ∉ baseOrder ++ (emitted ++ entries) => absent now),
          Bool.false_and]
      · have stored := (child_depth E r old h q v oldChild).2.1
        have same := (untouched v here).1.trans ((cut.original v prior).1.trans stored)
        have absent : v ∉ baseOrder ++ (emitted ++ entries) := by
          rw [←List.append_assoc,List.mem_append]
          exact fun hit => hit.elim prior here
        simp only [decide_eq_true prior,decide_eq_true same,decide_eq_true absent,Bool.true_and]
  refine ⟨out,run,by simpa only [List.append_assoc] using nextReady,newCounts,?_,?_,?_,trace,visits,?_,?_⟩
  · intro q member
    exact (untouched q (disjoint q (List.mem_append_left _ (inBase q member)))).2.trans (levels q member)
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro v
      rw [List.mem_append]
      constructor
      · rintro (earlier | here)
        · obtain ⟨distance,q,rank,chosen⟩ := (cut.previous v).mp earlier
          exact ⟨distance,q,by omega,chosen⟩
        · obtain ⟨distance,chosen⟩ := (exactAt v).mp here
          exact ⟨distance,p,by omega,chosen⟩
      · rintro ⟨distance,q,rank,chosen⟩
        by_cases earlier : layer.idxOf q < i
        · exact Or.inl ((cut.previous v).mpr ⟨distance,q,earlier,chosen⟩)
        · have eq : q = p := equal_rank r layer q p chosen.1 pMem (by omega)
          exact Or.inr ((exactAt v).mpr ⟨distance,eq ▸ chosen⟩)
    · intro q member later
      have other : q ≠ p := by intro same; rw [same,pRank] at later; omega
      exact remaining q other (Or.inl ⟨member,by omega⟩)
    · intro v unused
      rw [←List.append_assoc,List.mem_append] at unused
      have before := fun member => unused (Or.inl member)
      have after := untouched v (fun hit => unused (Or.inr hit))
      have fields := cut.original v before
      exact ⟨after.1.trans fields.1,after.2.trans fields.2⟩
    · intro q member
      exact (frame.1 q (List.mem_append_left _ (inBase q member))).trans (cut.buckets q member)
    · intro v distance unused
      rw [←List.append_assoc,List.mem_append] at unused
      have before : v ∉ baseOrder ++ emitted := fun member => unused (Or.inl member)
      have watching := cut.watches v distance before
      obtain ⟨q,earliest,selected⟩ := entry.route v distance
      have safeWatch : s.queues.exclude v = true ∨
          ∃ q ∈ baseOrder ++ emitted, VirtualTree.parent r s.tree v = some q := by
        cases selected with
        | promote _ offer _ =>
          left
          apply ready.marked.queued q v
          left
          simpa only [bucket,cut.buckets q earliest.1] using offer
        | monitor _ watch _ _ =>
          exact Or.inl (ready.marked.monitored v (watching.trans watch))
        | retain stored _ _ _ _ _ _ =>
          exact Or.inr ⟨q,List.mem_append_left _ (inBase q earliest.1),(cut.original v before).1.trans stored⟩
      exact (frame.2.2 v (fun hit => unused (Or.inr hit)) safeWatch).trans watching
    · intro q d later metric
      have other : q ≠ p := by
        intro same
        subst q
        have eq := distance_determined G r p d lvl metric ((entry.owners p).mp pMem)
        omega
      exact remaining q other (Or.inr ⟨d,later,metric⟩)
  · intro v here
    exact ⟨((exactAt v).mp here).2,labels v here⟩
  · have flags (v : α) (member : v ∈ entries) :
        (v ∈ bucket s.queues.here p ∨ s.queues.monitor v = true) ↔ start.queues.exclude v = true := by
      obtain ⟨distance,own⟩ := (exactAt v).mp member
      have unused := owner_unwritten G r old lvl i baseOrder layer scans emitted start s entry cut p v pRank distance own
      obtain ⟨q,earliest,route⟩ := entry.route v distance
      have eq := unique_earliest G r layer q p v earliest own
      subst q
      have bucketEq : bucket s.queues.here p = bucket start.queues.here p := by simp only [bucket,cut.buckets p pMem]
      rw [bucketEq,cut.watches v distance unused]
      cases route with
      | promote _ offered _ =>
        simp [offered,entry.marked.queued p v (Or.inl offered)]
      | monitor _ watching _ _ =>
        simp [watching,entry.marked.monitored v watching]
      | retain _ quiet noOffer _ _ _ unmarked =>
        simp [quiet,noOffer p,unmarked]
    intro v
    change v ∈ scanList s p entries ↔ _
    simp only [scanList,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun pair => ⟨pair.1,(flags v pair.1).mp pair.2⟩,fun pair => ⟨pair.1,(flags v pair.1).mpr pair.2⟩⟩
  · intro q settled
    have exactRows := rows_after_dispatch r p s.tree after.tree (baseOrder ++ emitted) entries before
      allPhysical nextReady.tree physicalOwner rowFrame
      (fun v mem => (untouched v (disjoint v mem)).1) distinct q settled
    simpa only [List.append_assoc] using exactRows

end DynamicLexBFS.OrdinaryBFSLiveSweepStep
