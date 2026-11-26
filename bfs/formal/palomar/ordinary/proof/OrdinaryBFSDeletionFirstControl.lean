module
public import OrdinaryBFSDeletionFirstState
public import OrdinaryBFSDeletionControl
public import OrdinaryBFSInsertionStop

@[expose] public section

set_option autoImplicit false

/-! BFS:28–29. The actual first sweep either stops with complete
reachability, or produces the next exact owner interval with checked
stored levels and a strictly smaller remaining capacity. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionFirstControl
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionFirstWindow
open OrdinaryBFSDeletionFirstState OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionControl
open OrdinaryBFSDeletionFirstLayer OrdinaryBFSNumberingSweep OrdinaryBFSInsertionStop
open ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

def initialSweep (start : Active α) (ends : Array Nat) : Sweep α :=
  ⟨initialBody start,start.window,start.depth,ends⟩

theorem complete_at_stop (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (depth : Nat) (base : Numbering α)
    (done : List α) (after : Result α) (baseSize : base.readSize = old.order.length)
    (numbered : Prefix base after.body.numbering (done ++ after.written))
    (layer : ∀ v, v ∈ after.written ↔ AtDistance (Dynamic.update false E x y) r v depth)
    (covered : ∀ v, v ∈ done ++ after.written ↔
      ∃ d, d ≤ depth ∧ AtDistance (Dynamic.update false E x y) r v d)
    (stopped : after.written = [] ∨ after.body.numbering.readSize < after.body.numbering.next) :
    ∀ v, v ∈ done ++ after.written ↔ Reachable (Dynamic.update false E x y) r v := by
  have onOld (v : α) (mem : v ∈ done ++ after.written) : v ∈ old.order := by
    obtain ⟨d,_,atDepth⟩ := (covered v).1 mem
    exact old_member_from_walk E r x y v old valid d atDepth.1
  intro v
  constructor
  · intro mem
    obtain ⟨_,_,distance⟩ := (covered v).1 mem
    exact Metric.walk_reachable _ r distance.1
  · intro reached
    rcases stopped with empty | full
    · obtain ⟨d,distance⟩ := shortest_from_reachable _ r v reached
      by_cases already : d ≤ depth
      · exact (covered v).2 ⟨d,already,distance⟩
      · obtain ⟨w,present⟩ := shortest_prefix _ r depth d v distance (by omega)
        have written := (layer w).2 present
        rw [empty] at written
        simp at written
    · have vOld := (valid.view.bfs.2.2.1 v).1 (ArxivBFSMonotonic.deletion_reach E r x y v reached)
      apply Classical.byContradiction
      intro absent
      have detect : old.order.length ≤ (done ++ after.written).length := by
        rw [numbered.readSize,numbered.next,baseSize] at full
        have bound := Nat.le_max_left old.order.length (done ++ after.written).length
        omega
      have extra : (v :: (done ++ after.written)).Nodup := List.nodup_cons.mpr ⟨absent,numbered.unique⟩
      have fits : (v :: (done ++ after.written)).length ≤ old.order.length :=
        extra.length_le_of_subset (fun q here => by
          rcases List.mem_cons.mp here with same | earlier
          · exact same.symm ▸ vOld
          · exact onOld q earlier)
      simp only [List.length_cons] at fits
      omega

theorem first_control (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (store : ∀ k, ends[k]? = old.ends k)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) :
    ∃ start out action, firstRepair old r tree sizes x y pred = some (.running start out) ∧
      step r start.scan (initialSweep start ends) = some action ∧
      (match action with
      | .done final =>
        final.body = out.body ∧ final.ends.size = start.depth ∧
        (∀ v, v ∈ old.order.take start.window.last ++ out.written ↔
          Reachable (Dynamic.update false E x y) r v)
      | .again next =>
        next.body = out.body ∧ next.depth = start.depth+1 ∧
        next.window.first ≤ next.window.last ∧
        next.window.last+1-next.window.first = out.written.length ∧
        remaining next < remaining (initialSweep start ends) ∧
        (∀ j < out.written.length, ∃ p,
          next.body.numbering.read (next.window.first+j) = some p ∧
          next.body.tree.level p = some start.depth ∧ AtDistance (Dynamic.update false E x y) r p start.depth)) := by
  obtain ⟨start,out,first,facts,_,_,numbered,layer,covered,levels,_⟩ :=
    first_joint_state E r x y old valid tree linked sizes counts pred rows edge
  have swept := (first_components old r x y tree sizes pred start out first).2
  have actualDepth := facts.depth
  have positive : 0 < start.depth := by omega
  have atEnd : ends[start.depth-1]? = some start.window.last := by
    rw [store,facts.depth,Nat.add_sub_cancel]
    exact facts.endpoint
  have slot := (Array.getElem?_eq_some_iff.mp atEnd).1
  let before := initialSweep start ends
  let retained := old.order.take start.window.last
  have prior : Prefix start.numbering before.body.numbering retained := by
    change Prefix start.numbering start.numbering _
    rw [facts.numbering,facts.write]
    exact begin_prefix E r old valid _ facts.bounded
  have write : before.body.numbering.next = before.window.last+1 := by
    change start.numbering.next = start.window.last+1
    rw [facts.numbering]
    exact facts.write
  have cursor : out.body.numbering.next = before.body.numbering.next+out.written.length := by
    rw [numbered.next,prior.next,List.length_append]
    dsimp only [retained]
    omega
  change before.depth-1 < before.ends.size at slot
  obtain ⟨action,advanced⟩ := finish_available before out (Nat.le_of_lt slot)
  have ran : step r start.scan before = some action := by
    simpa [step,before,initialSweep,swept] using advanced
  refine ⟨start,out,action,first,ran,?_⟩
  cases action with
  | done final =>
    have fields := finish_done_boundary before out final positive (Nat.le_of_lt slot) advanced
    obtain ⟨updated,recorded,_,_⟩ := record_available before.ends (before.depth-1) before.window.last (Nat.le_of_lt slot)
    have stopped := (finish_stops before out updated recorded write cursor).1 ⟨final,advanced⟩
    have baseSize : start.numbering.readSize = old.order.length := by rw [facts.numbering]; rfl
    exact ⟨fields.1,fields.2.1,complete_at_stop E r x y old valid start.depth start.numbering
      retained out baseSize numbered layer covered stopped⟩
  | again next =>
    obtain ⟨body,depth,_,_,_,nonempty,span,_,less⟩ :=
      finish_continues start.numbering before next out retained prior numbered write advanced
    have nextReads := new_owner_slots start.numbering before next out retained prior numbered write advanced
    refine ⟨body,depth,nonempty,span,less,?_⟩
    intro j inside
    let vertex := out.written[j]
    have member : vertex ∈ out.written := List.getElem_mem inside
    refine ⟨vertex,?_,?_,(layer vertex).1 member⟩
    · rw [nextReads j inside]
      exact List.getElem?_eq_getElem inside
    · rw [body,levels vertex,ite_eq_left member]

end DynamicLexBFS.OrdinaryBFSDeletionFirstControl
