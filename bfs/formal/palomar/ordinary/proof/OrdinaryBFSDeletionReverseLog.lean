module
public import OrdinaryBFSDeletionScan
public import OrdinaryBFSDeletionVisitOrder

@[expose] public section

set_option autoImplicit false

/-! BFS:29. The actual cleanup log is a duplicate-free subsequence
of the prescan in reverse level order. Old children are visited before
their old parents in the cleanup. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionReverseLog
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSDeletionTraversal
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionLinkedScan OrdinaryBFSDeletionVisitOrder
open OrdinaryBFSInitialParent
variable {α : Type} [DecidableEq α]

theorem reverse_log_sublist (old : State α) (top : α) (pred : α → List α) (s : Scan α)
    (visits : List (α × α)) :
    (run old top pred s visits).reverseLog.Sublist ((visits.map Prod.snd).reverse ++ s.reverseLog) := by
  induction visits generalizing s with
  | nil => simp [run]
  | cons pair tail ih =>
    have comes := (incoming_log old top pair.2 s (pred pair.2)).2
    have add : (visit old top pred s pair).reverseLog.Sublist (pair.2 :: s.reverseLog) := by
      simp only [visit]
      split
      · simp only [comes]
        exact List.Sublist.refl _
      · rw [comes]
        exact List.sublist_cons_self _ _
    have within := (ih (visit old top pred s pair)).trans ((List.Sublist.refl _).append add)
    simpa only [run,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using within

theorem walk_level_order (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (fuel depth : Nat) (layer visits : List (α × α)) (returned : walk old.children fuel layer = some visits)
    (sameDepth : ∀ p v, (p,v) ∈ layer → old.level v = depth) :
    (∀ v ∈ visits.map Prod.snd, depth ≤ old.level v) ∧
      (visits.map Prod.snd).Pairwise (fun u v => old.level u ≤ old.level v) := by
  induction fuel generalizing depth layer visits with
  | zero =>
    cases layer with
    | nil => simp [walk] at returned; subst visits; simp
    | cons a rest => simp [walk] at returned
  | succ fuel ih =>
    cases layer with
    | nil => simp [walk] at returned; subst visits; simp
    | cons first rest =>
      let frontier := next old.children (first::rest)
      have recursive : (walk old.children fuel frontier).map ((first::rest) ++ ·) = some visits := returned
      cases deeper : walk old.children fuel frontier with
      | none => simp [deeper] at recursive
      | some tail =>
        have nextDepth (p v : α) (seen : (p,v) ∈ frontier) : old.level v = depth+1 := by
          obtain ⟨⟨q,parent⟩,child⟩ := (next_mem old.children (first::rest) p v).1 seen
          rw [(child_depth E r old valid p v child).2.2,sameDepth q p parent]
        have linked : (first::rest) ++ tail = visits := by simpa [deeper] using recursive
        subst visits
        obtain ⟨later,ordered⟩ := ih (depth+1) frontier tail deeper nextDepth
        have current (v : α) (mem : v ∈ (first::rest).map Prod.snd) : old.level v = depth := by
          obtain ⟨⟨p,u⟩,seen,equal⟩ := List.mem_map.mp mem
          cases equal
          exact sameDepth p u seen
        simp only [List.map_append]
        refine ⟨?_,List.pairwise_append.mpr ⟨?_,ordered,?_⟩⟩
        · intro v mem
          rcases List.mem_append.mp mem with now | next
          · simpa only [current v now] using Nat.le_refl depth
          · have bound := later v next
            omega
        · apply List.pairwise_iff_getElem.mpr
          intro a b ha hb early
          rw [current _ (List.getElem_mem ha),current _ (List.getElem_mem hb)]
          exact Nat.le_refl depth
        · intro u hu v hv
          rw [current u hu]
          have bound := later v hv
          omega

theorem linked_reverse_log (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (cut : old.parent y = some x) (scan : Scan α)
    (scanned : linkedScan old r tree sizes x y pred = some scan) :
    scan.reverseLog.Nodup ∧ scan.reverseLog.Pairwise (fun u v => old.level v ≤ old.level u) := by
  obtain ⟨visits,returned,_⟩ := linked_subtree_walk E r old valid tree linked sizes counts x y cut
  have actual : run old y pred empty visits = scan := by
    simpa [linked_scan_trace,returned] using scanned
  have unique := linked_visits_unique E r old valid tree linked sizes counts x y visits returned
  have walk := (linked_walk_eq r old tree linked sizes counts x y old.order.length).symm.trans returned
  have sorted := (walk_level_order E r old valid _ (old.level y) _ visits walk (fun p v mem => by
    have same := congrArg Prod.snd (List.mem_singleton.mp mem)
    exact congrArg old.level same)).2
  have sub := reverse_log_sublist old y pred empty visits
  rw [actual] at sub
  change scan.reverseLog.Sublist ((visits.map Prod.snd).reverse ++ []) at sub
  rw [List.append_nil] at sub
  have separate : (visits.map Prod.snd).Pairwise (fun u v => v ≠ u) := unique.imp Ne.symm
  exact ⟨(List.pairwise_reverse.mpr separate).sublist sub,(List.pairwise_reverse.mpr sorted).sublist sub⟩

end DynamicLexBFS.OrdinaryBFSDeletionReverseLog
