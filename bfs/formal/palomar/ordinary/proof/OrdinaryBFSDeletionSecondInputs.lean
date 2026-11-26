module
public import OrdinaryBFSDeletionFirstControl
public import OrdinaryBFSDeletionFirstRows
public import OrdinaryBFSDeletionLayerCoverage

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The first actual continuation supplies the full metric and
parent frame needed by the general layer membership theorem. The
physical cursor names exactly the just-emitted owners. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionSecondInputs
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionFirstWindow
open OrdinaryBFSDeletionFirstState OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionControl
open OrdinaryBFSDeletionFirstControl OrdinaryBFSDeletionWindowRows OrdinaryBFSDeletionLayerCoverage
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionTraversal OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionRepairState OrdinaryBFSNumberingSweep
open ArxivBFSBridge
variable {α : Type} [DecidableEq α]

theorem first_continuation_invariant (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) (ends : Array Nat) (start : Active α) (out : Result α) (next : Sweep α)
    (first : firstRepair old r tree sizes x y pred = some (.running start out))
    (continued : step r start.scan (initialSweep start ends) = some (.again next)) :
    let done := old.order.take start.window.last ++ out.written
    let fuel := next.window.last+1-next.window.first
    next.depth = start.depth+1 ∧ 0 < next.window.first ∧ next.window.first ≤ next.window.last ∧
    next.window.last+1 = next.body.numbering.next ∧
    linkedScan old r tree sizes x y pred = some start.scan ∧
    TreeReady r next.body ∧ Pending start.scan next.body ∧ next.body.tree.present = tree.present ∧
    Prefix start.numbering next.body.numbering done ∧
    (∀ v, next.body.tree.level v =
      if v ∈ out.written then some start.depth else (guardState old).level v) ∧
    LayerFacts (Dynamic.update false E x y) r y old next.body done next.window.first fuel start.depth := by
  obtain ⟨sameStart,sameOut,executed,facts,ready,pending,numbered,layer,covered,levels,parents⟩ :=
    first_joint_state E r x y old valid tree linked sizes counts pred rows edge
  obtain ⟨a,b⟩ := FirstResult.running.inj (Option.some.inj (first.symm.trans executed))
  subst sameStart
  subst sameOut
  obtain ⟨entry,returned⟩ := first_components old r x y tree sizes pred start out first
  obtain ⟨canonical,computed,scanned,_⟩ := first_guard_facts E r x y old valid tree linked sizes counts pred rows edge
  have c := Entry.repair.inj (Option.some.inj (entry.symm.trans computed))
  subst canonical
  have outer := first_repair E r x y old valid tree linked sizes counts pred rows
  have marks : out.body.tree.present = tree.present ∧
      (∀ v, out.body.excluded v = true ↔ v ∈ out.written ∧ Below old.parent y v) := by
    rcases outer with ⟨unchanged,_,_⟩ | ⟨givenStart,givenOut,checked,_,_,domain,_,_,exclusion⟩
    · rw [first] at unchanged
      cases unchanged
    · obtain ⟨sameA,sameB⟩ := FirstResult.running.inj (Option.some.inj (first.symm.trans checked))
      subst givenStart
      subst givenOut
      exact ⟨domain,exclusion⟩
  let before := initialSweep start ends
  have finishStep : finish before out = some (.again next) := by
    simpa [step,before,initialSweep,returned] using continued
  let retained := old.order.take start.window.last
  have prior : Prefix start.numbering before.body.numbering retained := by
    change Prefix start.numbering start.numbering _
    rw [facts.numbering,facts.write]
    exact begin_prefix E r old valid _ facts.bounded
  have writes : before.body.numbering.next = before.window.last+1 := by
    change start.numbering.next = start.window.last+1
    rw [facts.numbering]
    exact facts.write
  obtain ⟨body,depth,firstAt,last,_,within,span,_,_⟩ :=
    finish_continues start.numbering before next out retained prior numbered writes finishStep
  have reads := new_owner_slots start.numbering before next out retained prior numbered writes finishStep
  have onNext (p : α) : OwnerInWindow next.body next.window.first
      (next.window.last+1-next.window.first) p ↔ p ∈ out.written := by
    constructor
    · rintro ⟨j,lo,hi,atSlot⟩
      have within : j-next.window.first < out.written.length := by omega
      have read := reads (j-next.window.first) within
      rw [show next.window.first + (j-next.window.first) = j by omega] at read
      exact List.mem_of_getElem? (read.symm.trans atSlot)
    · intro present
      obtain ⟨j,within,slot⟩ := List.mem_iff_getElem.mp present
      refine ⟨next.window.first+j,by omega,by omega,?_⟩
      exact (reads j within).trans (List.getElem?_eq_some_iff.2 ⟨within,slot⟩)
  obtain ⟨priorPending,offered,owners,beforeWrite,distinct⟩ := first_parameters E r x y old valid pred start facts edge
  have targets (p v : α) (mem : v ∈ start.scan.candidates p) : Below old.parent y v :=
    ((facts.listed p v).1 mem).1
  have unwritten := (run_window_rows r start.depth start.scan (Below old.parent y) facts.partition targets
    (start.window.last+1-start.window.first) start.window.first (initialBody start)
    facts.ready priorPending offered owners beforeWrite distinct out returned).2.2
  have avoids (v : α) (mem : v ∈ retained) : ¬ Below old.parent y v := by
    intro subtree
    have lo := subtree_depth E r x y v old valid edge subtree
    have hi := ((prefix_window E r x y old valid pred start facts v).1 mem).2
    omega
  have positive : 0 < next.window.first := by rw [firstAt,prior.next]; omega
  refine ⟨depth,positive,within,last.trans (congrArg (fun t : Body α => t.numbering.next) body).symm,
    scanned,?_,?_,(congrArg (fun t : Body α => t.tree.present) body).trans marks.1,?_,?_,?_⟩
  · rw [body]
    exact ready
  · rw [body]
    exact pending
  · rw [body]
    exact numbered
  · intro v
    rw [body]
    exact levels v
  · refine ⟨covered,fun p => (onNext p).trans (layer p),?_,?_,?_⟩
    · intro v seen p chasing selected
      have pEmitted := (onNext p).1 chasing
      have pNotRetained : p ∉ retained := fun inBoth =>
        (List.nodup_append.mp numbered.unique).2.2 p inBoth p pEmitted rfl
      rw [body] at selected
      rcases List.mem_append.mp seen with priorV | presentV
      · have absent : v ∉ out.written := fun mem =>
          (List.nodup_append.mp numbered.unique).2.2 v priorV v mem rfl
        have notY : v ≠ y := fun same => avoids v priorV (same.symm ▸ Below.start)
        rw [unwritten v absent] at selected
        change VirtualTree.parent r start.tree v = some p at selected
        rw [facts.parents v,ite_eq_right notY] at selected
        have parentV := (prefix_window E r x y old valid pred start facts v).1 priorV
        have nonroot : v ≠ r := by
          intro eq
          rw [eq,valid.view.root_parent] at selected
          cases selected
        have pOld := (earlier_parent E r old valid v p parentV.1 nonroot selected).1
        have strict := (OrdinaryBFSInitialParent.child_depth E r old valid p v
          ((children_exact E r old valid p v).2 selected)).2.2
        exact pNotRetained ((prefix_window E r x y old valid pred start facts p).2 ⟨pOld,by omega⟩)
      · obtain ⟨q,retains,parent,_,_⟩ := parents v presentV
        have same := Option.some.inj (parent.symm.trans selected)
        exact pNotRetained (same ▸ retains)
    · intro v fresh
      rw [body,unwritten v (fun mem => fresh (List.mem_append_right _ mem))]
      exact facts.parents v
    · intro v
      rw [body,marks.2]
      constructor
      · rintro ⟨mem,affected⟩
        exact ⟨List.mem_append_right _ mem,affected⟩
      · rintro ⟨mem,affected⟩
        rcases List.mem_append.mp mem with early | late
        · exact (avoids v early affected).elim
        · exact ⟨late,affected⟩

end DynamicLexBFS.OrdinaryBFSDeletionSecondInputs
