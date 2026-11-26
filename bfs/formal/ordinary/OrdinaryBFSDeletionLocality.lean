module
public import OrdinaryBFSDeletionUpdate
public import OrdinaryBFSDeletionRepairFrame

@[expose] public section

set_option autoImplicit false

/-! BFS:37. The returned deletion certificate retains the old numbering
through the last owner at the cut. Earlier level boundaries retain their
stored values. Reached vertices outside the old deleted-edge subtree
retain their parent and level, and the sweep's order relation persists. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionLocality
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSDeletionEntry OrdinaryBFSDeletionUpdate
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionControl OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionFirstControl
open OrdinaryBFSDeletionLoopEntry OrdinaryBFSDeletionLoop OrdinaryBFSDeletionCleanupEntry OrdinaryBFSDeletionCleanupRun
open OrdinaryBFSDeletionCertificate OrdinaryBFSDeletionRepairFrame OrdinaryBFSDeletionBoundary
open OrdinaryBFSNumberingSweep OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionLayerParents
open OrdinaryBFSFirstLayerParents OrdinaryBFSInsertionFinishLabels Completion ArxivBFSBridge
variable {α : Type} [DecidableEq α]

theorem outside_fields (E : α → α → Bool) (r x y : α) (old updated : State α)
    (valid : Valid E r old) (correct : Valid (Dynamic.update false E x y) r updated)
    (ordered : updated.order.Pairwise (OutsideOrder old y)) (v : α) (mem : v ∈ old.order)
    (outside : ¬ Below old.parent y v) :
    v ∈ updated.order ∧ updated.parent v = old.parent v ∧ updated.level v = old.level v := by
  let G := Dynamic.update false E x y
  have path := outside_shortest E r x y v old valid mem outside
  have reaches : v ∈ updated.order :=
    (correct.view.bfs.2.2.1 v).1 (Metric.walk_reachable G r path.1)
  have shortest := correct.view.shortest v reaches
  refine ⟨reaches,?_,Nat.le_antisymm (shortest.2 _ path.1) (path.2 _ shortest.1)⟩
  by_cases root : v = r
  · subst v
    rw [correct.view.root_parent,valid.view.root_parent]
  · obtain ⟨p,pIn,arc,parent,_⟩ := valid.view.parents v mem root
    have pOutside : ¬ Below old.parent y p := fun inside => outside (.child inside parent)
    have pWalk := (outside_shortest E r x y p old valid pIn pOutside).1
    have pMem := (correct.view.bfs.2.2.1 p).1 (Metric.walk_reachable G r pWalk)
    have never : v ≠ y := fun eq => outside (eq.symm ▸ Below.start)
    have remains : G p v = true := by
      by_cases atX : p = x
      · subst p
        simp [G,Dynamic.update,Dynamic.changed,never,arc]
      · simp [G,Dynamic.update,atX,arc]
    have first : Earliest G updated.order p v := by
      refine ⟨pMem,remains,?_⟩
      intro w wMem arcNew
      apply Nat.le_of_not_gt
      intro prior
      have wOld := (valid.view.bfs.2.2.1 w).1
        (ArxivBFSMonotonic.deletion_reach E r x y w ((correct.view.bfs.2.2.1 w).2 wMem))
      have previous := outside_prefix_rank old y updated.order ordered w p wMem pMem prior pOutside
      have oldParent : ParentState.first E r old.order v = some p := by
        rw [←valid.earliest]
        exact parent
      have bound := earliest_le E r old.order v p w valid.view.bfs.2.1 root oldParent wOld
        (ArxivBFSMonotonic.delete_included E x y w v arcNew)
      omega
    rw [correct.earliest,parent]
    exact first_of_earliest G r updated.order p v correct.view.bfs.2.1 root first

theorem delete_tree_frame (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) :
    ∃ (body : Body α) (boundaries : Array Nat) (done : List α) (limit : Nat),
      delete old r tree sizes ends x y pred = some (.repaired body boundaries) ∧
      old.ends (old.level x) = some limit ∧
      (∀ i, 0 < i → i ≤ limit → body.numbering.read i = old.order[i-1]?) ∧
      (∀ v i, old.index v = some i → i ≤ limit → body.numbering.index v = some i) ∧
      (∀ k < old.level x, boundaries[k]? = ends[k]?) ∧
      (∀ v ∈ old.order, ¬ Below old.parent y v → v ∈ done ∧
        VirtualTree.parent r body.tree v = old.parent v ∧ body.tree.level v = some (old.level v)) ∧
      done.Pairwise (OutsideOrder old y) := by
  obtain ⟨start,final,done,depth,entered,scanned,ran,_,stopped⟩ := tree_deletion_repair_total E r x y old
    valid tree linked sizes counts pred edges cut ends endsSpec
  obtain ⟨actual,expected,_,facts⟩ := first_guard_facts E r x y old valid tree linked sizes counts pred edges cut
  have same := Entry.repair.inj (Option.some.inj (entered.symm.trans expected))
  subst actual
  have prepared := prepared_sweep_invariant E r x y old valid tree linked sizes pred cut start entered facts ends endsSpec
  let sweep := initialSweep start ends
  have positive : 0 < sweep.depth := by
    change 0 < start.depth
    rw [facts.depth]
    omega
  obtain ⟨numbers,endSize,endRead⟩ := repair_frame r start.scan _ sweep final positive prepared.endSlot ran
  have numeric := facts.numbering
  have entryNext : sweep.body.numbering.next = start.window.last+1 := by
    change start.numbering.next = _
    rw [numeric,facts.write]
    rfl
  have terminal : StoppedInvariant (Dynamic.update false E x y) r y old tree start.scan
      (fromState old start.window.write) final done depth := by
    simpa only [numeric] using stopped
  obtain ⟨sane,fields,rows⟩ := terminal_cleanup E r x y old valid tree linked sizes counts pred edges
    cut start.scan scanned start.window.write final done depth terminal
  let body := cleanup r start.scan.reverseLog final.body
  let boundaries := sealEnds final
  let after := representedState r body boundaries done
  have correct := (cleaned_certificate _ r y old tree start.scan start.numbering final done depth
    stopped body sane fields rows).1
  have through (i : Nat) (lo : 0 < i) (hi : i ≤ start.window.last) :
      body.numbering.read i = done[i-1]? ∧ done[i-1]? = old.order[i-1]? := by
    have oldEnough : i < sweep.body.numbering.next := by omega
    have finalEnough : i-1 < done.length := by
      have advances := numbers.next
      have exactLen := stopped.numbered.next
      omega
    have writes := sane.numbering.reads (i-1) finalEnough
    have before := stopped.numbered.readDone (i-1) finalEnough
    rw [show i-1+1 = i by omega] at writes before
    refine ⟨writes,before.symm.trans ((numbers.read i oldEnough).trans ?_)⟩
    change start.numbering.read i = _
    rw [numeric]
    simp [fromState,Nat.ne_of_gt lo]
  refine ⟨body,boundaries,done,start.window.last,by simp [delete,entered,ran,body,boundaries],facts.endpoint,
    fun i lo hi => (through i lo hi).1.trans (through i lo hi).2,?_,?_,?_,stopped.unaffected⟩
  · intro v i original bound
    obtain ⟨lo,oldAt⟩ := (base_inverse E r old valid start.window.write).1 v i original
    have source : old.order[i-1]? = some v := by simpa [fromState,Nat.ne_of_gt lo] using oldAt
    have atNew := (through i lo bound).2.trans source
    obtain ⟨within,located⟩ := List.getElem?_eq_some_iff.1 atNew
    have rank := stopped.numbered.unique.idxOf_getElem (i-1) within
    rw [located] at rank
    have member : v ∈ done := List.mem_of_getElem? atNew
    rw [sane.numbering.live v member,rank]
    simp only [Nat.sub_add_cancel lo]
  · intro k before
    have depthEq : sweep.depth = old.level x+1 := facts.depth
    have small : k < final.ends.size := by omega
    exact (seal_frame final k small).trans (endRead k (by omega))
  · intro v member outOfSubtree
    obtain ⟨reached,parent,level⟩ := outside_fields E r x y old after valid correct stopped.unaffected v member outOfSubtree
    have realLevel := (fields v reached).2
    have prior := stopped.levels.seen v reached (old.level v) (outside_shortest E r x y v old valid member outOfSubtree)
    exact ⟨reached,parent,realLevel.trans prior⟩

end DynamicLexBFS.OrdinaryBFSDeletionLocality
