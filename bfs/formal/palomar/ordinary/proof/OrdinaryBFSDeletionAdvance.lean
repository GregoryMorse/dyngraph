module
public import OrdinaryBFSDeletionFirstOrder
public import OrdinaryBFSDeletionFirstControl

@[expose] public section

set_option autoImplicit false

/-! BFS:28–29. The actual continuation preserves the parent invariant
and turns the emitted shortest layer into the next exact owner interval. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionAdvance
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionControl
open OrdinaryBFSDeletionLayerCoverage OrdinaryBFSDeletionLayerParents OrdinaryBFSDeletionWindowRows
open OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionRepairState OrdinaryBFSNumberingSweep
open OrdinaryBFSFirstLayerParents OrdinaryBFSInsertionLabels ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

def PrefixParents (G : α → α → Bool) (r : α) (s : Body α) (done : List α) : Prop :=
  ∀ v ∈ done, if v = r then VirtualTree.parent r s.tree v = none else
    ∃ p, VirtualTree.parent r s.tree v = some p ∧ Earliest G done p v

theorem extend_prefix_parents (G : α → α → Bool) (r : α) (s : Body α) (out : Result α)
    (done : List α) (depth : Nat) (prior : PrefixParents G r s done)
    (unique : (done ++ out.written).Nodup)
    (layer : ∀ v, v ∈ out.written → AtDistance G r v (depth+1))
    (parents : ∀ v ∈ out.written, ∃ p, VirtualTree.parent r out.body.tree v = some p ∧
      Earliest G (done ++ out.written) p v)
    (frame : ∀ v, v ∉ out.written → VirtualTree.parent r out.body.tree v = VirtualTree.parent r s.tree v) :
    PrefixParents G r out.body (done ++ out.written) := by
  intro v seen
  rcases List.mem_append.mp seen with early | new
  · have absent : v ∉ out.written := fun there =>
      (List.nodup_append.mp unique).2.2 v early v there rfl
    rw [frame v absent]
    have stored := prior v early
    by_cases root : v = r
    · simpa only [ite_eq_left root] using stored
    · rw [ite_eq_right root] at stored ⊢
      obtain ⟨p,chosen,first⟩ := stored
      exact ⟨p,chosen,earliest_append _ _ _ _ _ first⟩
  · have away : v ≠ r := by
      intro same
      subst v
      have least := (layer r new).2 0 (.root)
      omega
    rw [ite_eq_right away]
    exact parents v new

omit [DecidableEq α] in
theorem owner_window_continues (base : Numbering α) (s next : Sweep α) (out : Result α)
    (done : List α) (prior : Prefix base s.body.numbering done)
    (numbered : Prefix base out.body.numbering (done ++ out.written))
    (write : s.body.numbering.next = s.window.last+1)
    (again : finish s out = some (.again next)) (p : α) :
    OwnerInWindow next.body next.window.first (next.window.last+1-next.window.first) p ↔ p ∈ out.written := by
  obtain ⟨_,_,_,_,_,ordered,span,_,_⟩ := finish_continues base s next out done prior numbered write again
  have reads := new_owner_slots base s next out done prior numbered write again
  constructor
  · rintro ⟨j,lo,hi,found⟩
    have within : j-next.window.first < out.written.length := by omega
    have read := reads (j-next.window.first) within
    rw [show next.window.first+(j-next.window.first) = j by omega] at read
    exact List.mem_of_getElem? (read.symm.trans found)
  · intro emitted
    obtain ⟨j,bound,atJ⟩ := List.getElem_of_mem emitted
    refine ⟨next.window.first+j,by omega,by omega,?_⟩
    rw [reads j bound,List.getElem?_eq_getElem bound,atJ]

theorem continue_layer_facts (G : α → α → Bool) (r y : α) (old : State α)
    (base : Numbering α) (s next : Sweep α) (out : Result α) (done : List α) (depth : Nat)
    (facts : LayerFacts G r y old s.body done s.window.first (s.window.last+1-s.window.first) depth)
    (prior : Prefix base s.body.numbering done) (earlyParents : PrefixParents G r s.body done)
    (numbered : Prefix base out.body.numbering (done ++ out.written))
    (write : s.body.numbering.next = s.window.last+1)
    (layer : ∀ v, v ∈ out.written ↔ AtDistance G r v (depth+1))
    (covered : ∀ v, v ∈ done ++ out.written ↔ ∃ k, k ≤ depth+1 ∧ AtDistance G r v k)
    (newParents : ∀ v ∈ out.written, ∃ p, p ∈ done ∧ VirtualTree.parent r out.body.tree v = some p ∧
      Earliest G (done ++ out.written) p v)
    (frame : ∀ v, v ∉ out.written → VirtualTree.parent r out.body.tree v = VirtualTree.parent r s.body.tree v)
    (marks : ∀ v, out.body.excluded v = true ↔ s.body.excluded v = true ∨ (v ∈ out.written ∧ Below old.parent y v))
    (again : finish s out = some (.again next)) :
    LayerFacts G r y old next.body (done ++ out.written) next.window.first
      (next.window.last+1-next.window.first) (depth+1) ∧
    PrefixParents G r next.body (done ++ out.written) := by
  obtain ⟨body,_,_,_,_,_,_,_,_⟩ := finish_continues base s next out done prior numbered write again
  have onNext := owner_window_continues base s next out done prior numbered write again
  have distinct := (List.nodup_append.mp numbered.unique).2.2
  have disjoint (v : α) (priorMem : v ∈ done) (newMem : v ∈ out.written) : False :=
    distinct v priorMem v newMem rfl
  refine ⟨⟨covered,fun p => (onNext p).trans (layer p),?_,?_,?_⟩,?_⟩
  · intro v seen p owner selected
    have pEmitted := (onNext p).1 owner
    rw [body] at selected
    rcases List.mem_append.mp seen with early | new
    · rw [frame v (disjoint v early)] at selected
      have parents := earlyParents v early
      by_cases root : v = r
      · rw [ite_eq_left root,selected] at parents
        cases parents
      · rw [ite_eq_right root] at parents
        obtain ⟨q,chosen,first⟩ := parents
        have eq := Option.some.inj (chosen.symm.trans selected)
        exact disjoint p (eq ▸ first.1) pEmitted
    · obtain ⟨q,inPrior,chosen,_⟩ := newParents v new
      have eq := Option.some.inj (chosen.symm.trans selected)
      exact disjoint p (eq ▸ inPrior) pEmitted
  · intro v fresh
    rw [body,frame v (fun mem => fresh (List.mem_append_right _ mem))]
    exact facts.unwritten v (fun mem => fresh (List.mem_append_left _ mem))
  · intro v
    rw [body,marks,facts.excluded,List.mem_append,or_and_right]
  · rw [body]
    apply extend_prefix_parents G r s.body out done depth earlyParents numbered.unique (fun v => (layer v).1) _ frame
    intro v mem
    obtain ⟨p,_,chosen,first⟩ := newParents v mem
    exact ⟨p,chosen,first⟩

end DynamicLexBFS.OrdinaryBFSDeletionAdvance
