module
public import OrdinaryBFSDeletionFirstLayer
public import OrdinaryBFSDeletionFirstHit

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The first repaired layer stores an actual updated edge
from the earliest predecessor in the retained prefix. Every candidate
from that prefix is considered, and unaffected vertices keep their old
parent, which is earliest in the still unchanged prefix order. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionFirstParents
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionFirstWindow
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionScan OrdinaryBFSDeletionFirstLayer
open OrdinaryBFSDeletionCandidateEdges OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionRepairWindow
open OrdinaryBFSDeletionRepairState
open OrdinaryBFSDeletionWindowCoverage OrdinaryBFSDeletionFirstHit ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

theorem first_carried_parent (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (pred : α → List α) (start : Active α) (facts : FirstFacts r x y old pred start)
    (p v : α) (carried : VirtualTree.parent r start.tree v = some p) :
    old.parent v = some p ∧ Dynamic.update false E x y p v = true := by
  rw [facts.parents v] at carried
  by_cases removed : v = y
  · simp [removed] at carried
  · rw [ite_eq_right removed] at carried
    exact ⟨carried,(ArxivBFSNonTreeDeletion.delete_edge_preserved E x y p v
      (fun gone => removed gone.2)).trans (edge_of_parent E r old valid v p carried)⟩

theorem first_earliest_parents (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) :
    ∃ start out, firstRepair old r tree sizes x y pred = some (.running start out) ∧
      ∀ v ∈ out.written, ∃ p, p ∈ old.order.take start.window.last ∧
        VirtualTree.parent r out.body.tree v = some p ∧ Dynamic.update false E x y p v = true ∧
        (∀ q ∈ old.order.take start.window.last, Dynamic.update false E x y q v = true →
          old.order.idxOf p ≤ old.order.idxOf q) := by
  obtain ⟨start,entered,scanned,facts⟩ :=
    first_guard_facts E r x y old valid tree linked sizes counts pred rows edge
  obtain ⟨pending,offered,owners,before,_⟩ := first_parameters E r x y old valid pred start facts edge
  have targets (p v : α) (mem : v ∈ start.scan.candidates p) : Below old.parent y v :=
    ((facts.listed p v).1 mem).1
  let i := start.window.first
  let fuel := start.window.last+1-i
  let body := initialBody start
  obtain ⟨out,returned,_,_,_,_,_⟩ :=
    run_window r start.depth start.scan (Below old.parent y) facts.partition targets
      fuel i body facts.ready pending offered owners before
  refine ⟨start,out,?_,?_⟩
  · simp [firstRepair,entered,show runWindow r start.depth start.scan
      (start.window.last+1-start.window.first) start.window.first (initialBody start) = some out from returned]
  · intro v emitted
    obtain ⟨j,p,lower,upper,record,eligible,parent,least⟩ :=
      (run_window_first_hit r start.depth start.scan (Below old.parent y) facts.partition targets
        fuel i body facts.ready pending offered owners before out returned v).2 emitted
    have pOld := (owner_window E r x y old valid pred start facts p).1 ⟨j,lower,upper,record⟩
    have vShortest := (first_hits_layer E r x y old valid tree linked sizes counts pred rows edge
      start facts scanned v).1 ⟨j,p,lower,upper,record,eligible⟩
    have pArc : Dynamic.update false E x y p v = true := by
      rcases eligible with carried | ⟨candidate,_⟩
      · exact (first_carried_parent E r x y old valid pred start facts p v carried).2
      · exact (rows v p).1 ((facts.listed p v).1 candidate).2.1
    have retained := (prefix_window E r x y old valid pred start facts p).2 ⟨pOld.1,by simp [pOld.2]⟩
    refine ⟨p,retained,parent,pArc,?_⟩
    intro q qRetained qArc
    have qOld := (prefix_window E r x y old valid pred start facts q).1 qRetained
    have qMetric := (early_distances E r x y q old valid edge _ qOld.2).2 ⟨qOld.1,rfl⟩
    have lowerQ := vShortest.2 (old.level q+1) (.step qMetric.1 qArc)
    have qDepth : old.level q = old.level x := by
      have depth := facts.depth
      have bound := qOld.2
      omega
    by_cases inside : Below old.parent y v
    · have separate : q ≠ v := by
        intro same
        have qLvl := subtree_depth E r x y v old valid edge inside
        rw [←same,qDepth] at qLvl
        omega
      have candidate := (reached_owner_candidates E r x y old valid tree linked sizes counts edge pred rows
        start.scan scanned q v (Metric.walk_reachable _ r qMetric.1)).2 ⟨inside,separate,qArc⟩
      obtain ⟨k,first,last,stored⟩ := (owner_window E r x y old valid pred start facts q).2 ⟨qOld.1,qDepth⟩
      have notEarlier : ¬ k < j := fun earlier =>
        least k q first earlier stored (.inr ⟨candidate,rfl⟩)
      change start.numbering.read j = some p at record
      rw [facts.numbering] at record stored
      have jRank := (read_owner_index E r old valid _ _ _ record).2
      have kRank := (read_owner_index E r old valid _ _ _ stored).2
      omega
    · have retainedParent : old.parent v = some p := by
        rcases eligible with carried | ⟨candidate,_⟩
        · exact (first_carried_parent E r x y old valid pred start facts p v carried).1
        · exact (inside (targets p v candidate)).elim
      have nonroot : v ≠ r := by
        intro eq
        rw [eq,valid.view.root_parent] at retainedParent
        cases retainedParent
      rw [valid.earliest] at retainedParent
      exact earliest_le E r old.order v p q valid.view.bfs.2.1 nonroot retainedParent qOld.1
        (ArxivBFSMonotonic.delete_included E x y q v qArc)

theorem first_layer_with_parents (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) :
    ∃ start out, firstRepair old r tree sizes x y pred = some (.running start out) ∧
      FirstFacts r x y old pred start ∧ TreeReady r out.body ∧ Pending start.scan out.body ∧
      OrdinaryBFSNumberingSweep.Prefix start.numbering out.body.numbering
        (old.order.take start.window.last ++ out.written) ∧
      (∀ v, v ∈ out.written ↔ AtDistance (Dynamic.update false E x y) r v start.depth) ∧
      (∀ v, v ∈ old.order.take start.window.last ++ out.written ↔
        ∃ d, d ≤ start.depth ∧ AtDistance (Dynamic.update false E x y) r v d) ∧
      (∀ v ∈ out.written, ∃ p, p ∈ old.order.take start.window.last ∧
        VirtualTree.parent r out.body.tree v = some p ∧ Dynamic.update false E x y p v = true ∧
        ∀ q ∈ old.order.take start.window.last, Dynamic.update false E x y q v = true →
          old.order.idxOf p ≤ old.order.idxOf q) := by
  obtain ⟨start,out,returned,facts,ready,pending,numbered,layer,covered⟩ :=
    first_layer_exact E r x y old valid tree linked sizes counts pred rows edge
  obtain ⟨sameStart,sameOut,parentsReturned,parents⟩ :=
    first_earliest_parents E r x y old valid tree linked sizes counts pred rows edge
  obtain ⟨startEq,outEq⟩ := FirstResult.running.inj (Option.some.inj (returned.symm.trans parentsReturned))
  subst sameStart
  subst sameOut
  exact ⟨start,out,returned,facts,ready,pending,numbered,layer,covered,parents⟩

end DynamicLexBFS.OrdinaryBFSDeletionFirstParents
