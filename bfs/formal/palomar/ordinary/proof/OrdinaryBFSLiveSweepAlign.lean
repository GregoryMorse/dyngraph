module
public import OrdinaryBFSLiveSweepRows

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The first-child index test suffices at a live sweep
cut. At a quiet owner, every original vertex before its first
retained child has already been written. -/
namespace DynamicLexBFS.OrdinaryBFSLiveSweepAlign
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents
open OrdinaryBFSFrontierPriority OrdinaryBFSFastAlignment OrdinaryBFSInsertionQueues
open OrdinaryBFSLiveSweepRows OrdinaryBFSNumberingSweep OrdinaryBFSParentLoop
open OrdinaryBFSLayerPredecessors OrdinaryBFSInitialParent OrdinaryBFSNextScanMetric Completion
variable {α : Type} [DecidableEq α]

theorem before_quiet_owner (G : α → α → Bool) (r : α) (old : State α) (lvl : Nat)
    (baseOrder layer scans : List α) (start : OrdinaryBFSParentBody.State α)
    (entry : SweepEntry G r old lvl baseOrder layer scans start)
    (p q : α) (pMem : p ∈ layer) (qMem : q ∈ layer) (pQuiet : p ∉ scans)
    (qOld : q ∈ old.order) (qLevel : old.level q = lvl) (before : old.order.idxOf q < old.order.idxOf p) :
    layer.idxOf q < layer.idxOf p := by
  apply Nat.lt_of_not_ge
  intro opposite
  rcases Nat.lt_or_eq_of_le opposite with earlier | equal
  · have later := List.pairwise_iff_getElem.mp entry.quietOrder (layer.idxOf p) (layer.idxOf q)
      (List.idxOf_lt_length_of_mem pMem) (List.idxOf_lt_length_of_mem qMem) earlier
    simp only [List.getElem_idxOf] at later
    have reversed := later pQuiet qOld qLevel
    omega
  · have same := equal_rank r layer p q pMem qMem equal
    rw [same] at before
    omega

theorem sweep_fast_alignment (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (lvl i baseNext : Nat) (baseOrder layer scans emitted : List α)
    (start s : OrdinaryBFSParentBody.State α) (p : α) (pMem : p ∈ layer) (pRank : layer.idxOf p = i)
    (entry : SweepEntry (Dynamic.update true E x y) r old lvl baseOrder layer scans start)
    (cut : BeforeOwner (Dynamic.update true E x y) r old lvl baseOrder layer emitted i start s)
    (written : Prefix (fromState old baseNext) s.numbering (baseOrder ++ emitted)) :
    let row := retained old p (baseOrder ++ emitted)
    fast s p row → Aligned s.numbering row := by
  let row := retained old p (baseOrder ++ emitted)
  let G := Dynamic.update true E x y
  change fast s p row → Aligned s.numbering row
  cases shape : row with
  | nil => intro _ j v read; simp at read
  | cons first rest =>
    intro quick
    have firstMem : first ∈ row := by rw [shape]; simp
    have empty : start.queues.here p = none := (cut.buckets p pMem).symm.trans quick.1
    have exactAt := owner_entries E r old h x y lvl i baseOrder layer scans emitted start s p pMem pRank entry cut
    obtain ⟨metric,earliest⟩ := (exactAt first).mp (List.mem_append_left _ firstMem)
    obtain ⟨q,chosen,route⟩ := entry.route first metric
    have same := unique_earliest G r layer q p first chosen earliest
    subst q
    have anchor : first ∈ old.order ∧ old.level first = lvl+1 ∧ p ∉ scans := by
      cases route with
      | promote _ offer _ => simp [bucket,empty] at offer
      | monitor _ _ enabled _ => exact False.elim (enabled empty)
      | retain _ _ _ known depth silent _ => exact ⟨known,depth,silent⟩
    obtain ⟨firstOld,firstDepth,pQuiet⟩ := anchor
    have firstOwned : first ∈ old.children p := (List.mem_filter.mp firstMem).1
    have firstParent := (child_depth E r old h p first firstOwned).2.1
    obtain ⟨_,pOld,_⟩ := old_child_depth E r old h p first firstParent
    have rootOther : first ≠ r := by intro eq; rw [eq,h.view.root_level] at firstDepth; omega
    have sortedRow : (first::rest).Pairwise (fun u v => old.order.idxOf u < old.order.idxOf v) := by
      rw [←shape]
      exact ((old_ranks_ordered E r old h).sublist (by
        rw [h.childLists p]
        exact List.filter_sublist)).sublist List.filter_sublist
    have includes (v : α) (before : v ∈ old.order.take (old.order.idxOf first)) : v ∈ baseOrder ++ emitted := by
      have vOld := (List.take_sublist _ _).subset before
      have earlier := rank_of_take E r old h _ v before
      have originalLevel := h.view.sorted (old.order.idxOf v) (old.order.idxOf first)
        (Nat.le_of_lt earlier) (List.idxOf_lt_length_of_mem firstOld)
      rw [at_index old.order r v vOld,at_index old.order r first firstOld] at originalLevel
      have walk := ArxivBFSMonotonic.walk_mono E G (ArxivBFSMonotonic.insert_includes E x y)
        r v _ (h.view.shortest v vOld).1
      obtain ⟨d,short,least⟩ := shortest_within_walk G r v (old.level v) walk
      by_cases low : d ≤ lvl
      · exact List.mem_append_left _ ((entry.through v).mpr ⟨d,low,least⟩)
      · have level : old.level v = lvl+1 := by omega
        have eq : d = lvl+1 := by omega
        have vDistance : AtDistance G r v (lvl+1) := eq ▸ least
        have vRoot : v ≠ r := by intro same; rw [same,h.view.root_level] at level; omega
        obtain ⟨a,aOld,_,owns,depth⟩ := h.view.parents v vOld vRoot
        have aLevel : old.level a = lvl := by omega
        by_cases same : a = p
        · subst a
          by_cases already : v ∈ baseOrder ++ emitted
          · exact already
          · have inRow : v ∈ row := by
              refine List.mem_filter.mpr ⟨?_,decide_eq_true already⟩
              rw [h.childLists p]
              exact List.mem_filter.mpr ⟨vOld,decide_eq_true owns⟩
            rw [shape] at inRow
            rcases List.mem_cons.mp inRow with same | later
            · rw [same] at earlier
              omega
            · have greater := (List.pairwise_cons.mp sortedRow).1 v later
              omega
        · have noLater := parent_order E r old h v first a p vOld firstOld vRoot rootOther owns firstParent earlier
          have oldBefore : old.order.idxOf a < old.order.idxOf p :=
            Nat.lt_of_le_of_ne noLater (fun eq => same (equal_rank r old.order a p aOld pOld eq))
          obtain ⟨_,_,atLayer,edge⟩ := original_parent_at_equal_depth E r old h x y a v lvl vDistance level owns
          have aMem := (entry.owners a).mpr atLayer
          have prior := before_quiet_owner G r old lvl baseOrder layer scans start entry p a pMem aMem pQuiet
            aOld aLevel oldBefore
          obtain ⟨owner,selected,_⟩ := entry.route v vDistance
          have beforeCut : layer.idxOf owner < i := by
            rw [←pRank]
            exact Nat.lt_of_le_of_lt (selected.2.2 a aMem edge) prior
          exact List.mem_append_right _ ((cut.previous v).mpr ⟨vDistance,owner,beforeCut,selected⟩)
    have atCursor : s.numbering.index first = some s.numbering.next := quick.2
    exact retained_aligned E r old h baseNext s.numbering (baseOrder ++ emitted) p first rest
      written shape atCursor includes

end DynamicLexBFS.OrdinaryBFSLiveSweepAlign
