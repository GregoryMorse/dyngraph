module
public import OrdinaryBFSDeletionLoop

@[expose] public section

set_option autoImplicit false

/-! BFS:28–29. The actual cut establishes the invariant of the entire
repair loop. The old reachable numbering supplies the finite fuel. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionLoopEntry
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionFirstWindow OrdinaryBFSDeletionFirstLayer
open OrdinaryBFSDeletionFirstRows OrdinaryBFSDeletionFirstOrder OrdinaryBFSDeletionRepeatEntry
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionControl OrdinaryBFSDeletionFirstControl
open OrdinaryBFSDeletionLayerParents OrdinaryBFSDeletionStoredLevels OrdinaryBFSDeletionCompletedRows
open OrdinaryBFSDeletionLoop OrdinaryBFSNumberingSweep OrdinaryBFSParentLoop OrdinaryBFSInsertionOwnerRows
open OrdinaryBFSInsertionFirstRows OrdinaryBFSCountedRowFrame ArxivBFSBridge
open OrdinaryBFSDeletionAdvance OrdinaryBFSInsertionLabels
variable {α : Type} [DecidableEq α]

theorem prepared_sweep_invariant (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (pred : α → List α) (edge : old.parent y = some x)
    (start : Active α) (entered : prepare old r tree sizes x y pred = some (.repair start))
    (facts : FirstFacts r x y old pred start) (ends : Array Nat)
    (endsSpec : ∀ k, ends[k]? = old.ends k) :
    SweepInvariant (Dynamic.update false E x y) r y old tree start.scan start.numbering
      (initialSweep start ends) (old.order.take start.window.last) (old.level x) := by
  let G := Dynamic.update false E x y
  let done := old.order.take start.window.last
  have cut := prepared_tree old r x y tree sizes pred start entered
  have field : start.tree.level = (guardState old).level := by
    rw [cut,show (VirtualEdges.removeEdge r tree x y).1.level = tree.level by
      by_cases root : x = r <;> simp [VirtualEdges.removeEdge,root],linked.levels]
  have earlier (v : α) (mem : v ∈ done) := (prefix_window E r x y old valid pred start facts v).1 mem
  have trueDepth (v : α) (mem : v ∈ done) (d : Nat) (dist : AtDistance G r v d) : old.level v = d := by
    obtain ⟨oldMem,le⟩ := earlier v mem
    have metric := (early_distances E r x y v old valid edge _ le).2 ⟨oldMem,rfl⟩
    exact Nat.le_antisymm (metric.2 _ dist.1) (dist.2 _ metric.1)
  have levels : StoredLevels G r old (initialBody start) done := by
    refine ⟨?_,fun v _ => congrFun field v⟩
    intro v mem d metric
    change start.tree.level v = _
    rw [field]
    simp only [guardState,ite_eq_left (earlier v mem).1,trueDepth v mem d metric]
  have prior : Prefix start.numbering (initialBody start).numbering done := by
    change Prefix start.numbering start.numbering _
    rw [facts.numbering,facts.write]
    exact begin_prefix E r old valid _ facts.bounded
  have sorted : old.order.Pairwise (fun u v => old.order.idxOf u < old.order.idxOf v) := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb earlier
    simpa only [valid.view.bfs.2.1.idxOf_getElem a ha,valid.view.bfs.2.1.idxOf_getElem b hb] using earlier
  have retainedOrder : done.Pairwise (fun u v => old.order.idxOf u < old.order.idxOf v) :=
    sorted.sublist (List.take_sublist _ _)
  have outside : done.Pairwise (OutsideOrder old y) := by
    apply List.Pairwise.imp _ retainedOrder
    intro u v before _
    exact before
  have order : done.Pairwise (DepthOrder G r) := by
    apply List.Pairwise.imp_of_mem _ retainedOrder
    intro u v hu hv ranks j k ud vd
    have weak := valid.view.sorted _ _ (Nat.le_of_lt ranks) (List.idxOf_lt_length_of_mem (earlier v hv).1)
    rw [at_index old.order r u (earlier u hu).1,at_index old.order r v (earlier v hv).1,
      trueDepth u hu j ud,trueDepth v hv k vd] at weak
    exact weak
  have inputParents := prefix_parents_at_cut E r x y old valid pred start facts edge
  have root : done.head? = some r := by
    have positive : 0 < start.window.last := Nat.lt_of_lt_of_le facts.positive facts.within
    have head := valid.view.bfs.1
    have split : ∃ tail, old.order = r :: tail := by
      cases oldList : old.order with
      | nil => simp [oldList] at head
      | cons v tail => exact ⟨tail,by simpa [oldList] using head⟩
    obtain ⟨tail,oldList⟩ := split
    cases used : start.window.last with
    | zero => omega
    | succ n => simp [done,oldList,used]
  have initialRank : done.Pairwise (ParentOrder r (initialBody start).tree done) := by
    have comparePrefix (v : α) (mem : v ∈ done) : old.order.idxOf v = done.idxOf v := by
      calc
        old.order.idxOf v = (done ++ old.order.drop start.window.last).idxOf v :=
          congrArg (List.idxOf v) (List.take_append_drop start.window.last old.order).symm
        _ = done.idxOf v := by rw [List.idxOf_append,ite_eq_left mem]
    have chosen (v p : α) (mem : v ∈ done)
        (registered : VirtualTree.parent r (initialBody start).tree v = some p) :
        v ≠ r ∧ p ∈ done ∧ old.parent v = some p := by
      have avoidRoot : v ≠ r := by
        intro same
        have known := inputParents v mem
        rw [ite_eq_left same,registered] at known
        cases known
      have away : v ≠ y := by
        intro same
        have late := subtree_depth E r x y v old valid edge (same.symm ▸ Below.start)
        have early := (earlier v mem).2
        omega
      have registeredOld : old.parent v = some p :=
        ((facts.parents v).trans (ite_eq_right away)).symm.trans registered
      have known := inputParents v mem
      rw [ite_eq_right avoidRoot] at known
      obtain ⟨q,parent,first⟩ := known
      exact ⟨avoidRoot,Option.some.inj (parent.symm.trans registered) ▸ first.1,registeredOld⟩
    apply List.Pairwise.imp_of_mem _ retainedOrder
    intro u v hu hv ranks p q pu qv
    obtain ⟨ur,pm,oldP⟩ := chosen u p hu pu
    obtain ⟨vr,qm,oldQ⟩ := chosen v q hv qv
    have order := OrdinaryBFSState.parent_order E r old valid u v p q (earlier u hu).1
      (earlier v hv).1 ur vr oldP oldQ ranks
    simpa only [comparePrefix p pm,comparePrefix q qm] using order
  have endpoints : ∀ k < old.level x, ends[k]? = LevelEnds.endpoint (done.map (storedLevel start.tree)) k := by
    have labels : done.map (storedLevel start.tree) = done.map old.level := by
      apply List.map_congr_left
      intro v mem
      simp only [storedLevel,field,guardState,ite_eq_left (earlier v mem).1,Option.getD_some]
    have split : old.order.map old.level = done.map old.level ++ (old.order.drop start.window.last).map old.level := by
      rw [←List.map_append]
      exact congrArg (List.map old.level) (List.take_append_drop start.window.last old.order).symm
    intro k bound
    rw [endsSpec,valid.ends,split,labels]
    apply LevelEnds.below_cut _ _ (old.level x) k bound
    intro d mem
    obtain ⟨v,whereAt,level⟩ := List.mem_map.mp mem
    obtain ⟨i,found,value⟩ := List.getElem_of_mem whereAt
    have inOld : start.window.last+i < old.order.length := by
      simp only [List.length_drop] at found
      omega
    have atOld := (level_end E r old valid (old.level x) start.window.last facts.endpoint).2.2.2
      (start.window.last+i) inOld
    simp only [List.getElem_drop] at value
    rw [Relabel.position_eq old.order r _ inOld,value,level] at atOld
    have late : ¬ d ≤ old.level x := fun early => by have bound := atOld.1 early; omega
    omega
  obtain ⟨cutRows,physical,sub⟩ := cut_row_sublist E r x y old valid tree linked edge
  refine ⟨facts.depth,facts.positive,facts.within,?_,?_,facts.ready,?_,?_,prior,
    first_layer_facts E r x y old valid pred start facts edge,
    inputParents,levels,outside,order,?_,?_,root,initialRank,endpoints⟩
  · change start.numbering.next = start.window.last+1
    rw [facts.numbering]
    exact facts.write
  · change start.depth-1 ≤ ends.size
    rw [facts.depth,Nat.add_sub_cancel]
    have previous := (endsSpec (old.level x)).trans facts.endpoint
    exact Nat.le_of_lt (Array.getElem?_eq_some_iff.mp previous).1
  · exact (first_parameters E r x y old valid pred start facts edge).1
  · funext v
    change start.tree.present v = tree.present v
    cases before : tree.present v <;> cases after : start.tree.present v <;> try rfl
    · have oldMem := (facts.domain v).1 after
      have was := (linked_presence r old tree linked v).2 oldMem
      simp [before] at was
    · have oldMem := (linked_presence r old tree linked v).1 before
      have now := (facts.domain v).2 oldMem
      simp [after] at now
  · intro p k lt atK
    obtain ⟨_,pDepth⟩ := (early_distances E r x y p old valid edge k (by omega)).1 atK
    have apart : p ≠ x := fun same => by rw [same] at pDepth; omega
    have current : ChildRow r (initialBody start).tree p (old.children p) := by
      change ChildRow r start.tree p _
      rw [cut]
      exact before_cut_row E r x y p old valid tree linked edge apart
    have all v (mem : v ∈ old.children p) : v ∈ done := by
      obtain ⟨oldMem,_,label⟩ := OrdinaryBFSInitialParent.child_depth E r old valid p v mem
      exact (prefix_window E r x y old valid pred start facts v).2 ⟨oldMem,by omega⟩
    have sortedChildren : (old.children p).Pairwise (fun u v => old.order.idxOf u < old.order.idxOf v) := by
      rw [valid.childLists p]
      exact sorted.sublist List.filter_sublist
    have inside := sublist_of_ordered_subset old.order.idxOf _ done sortedChildren retainedOrder all
    have equal := retained_filter r (initialBody start).tree p done (old.children p) facts.ready.model
      current prior.unique inside
    change ChildRow r (initialBody start).tree p
      (done.filter (fun v => decide (VirtualTree.parent r (initialBody start).tree v = some p)))
    rw [←equal]
    exact current
  · intro p _ _ _
    refine ⟨cutRows p,?_,sub p⟩
    change ChildRow r start.tree p _
    rw [cut]
    exact physical p

theorem tree_deletion_repair_total (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k) :
    ∃ start final done depth, prepare old r tree sizes x y pred = some (.repair start) ∧
      linkedScan old r tree sizes x y pred = some start.scan ∧
      runRepair r start.scan (remaining (initialSweep start ends)+1) (initialSweep start ends) = some final ∧
      old.level x ≤ depth ∧
      StoppedInvariant (Dynamic.update false E x y) r y old tree start.scan start.numbering final done depth := by
  obtain ⟨start,entered,scanned,facts⟩ := first_guard_facts E r x y old valid tree linked sizes counts pred edges edge
  have initial := prepared_sweep_invariant E r x y old valid tree linked sizes pred edge start entered facts ends endsSpec
  have size : start.numbering.readSize = old.order.length := by simp [facts.numbering,fromState]
  obtain ⟨final,done,depth,finished,ordered,correct⟩ := run_repair_total E r x y old valid tree linked
    sizes counts pred edges edge start.scan scanned start.numbering size _ _ _ _ (Nat.lt_succ_self _) initial
  exact ⟨start,final,done,depth,entered,scanned,finished,ordered,correct⟩

end DynamicLexBFS.OrdinaryBFSDeletionLoopEntry
