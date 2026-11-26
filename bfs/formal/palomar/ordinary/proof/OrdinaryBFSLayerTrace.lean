module
public import OrdinaryBFSLayerScan

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Each scan in an actual child loop runs after its indexed
write and uses its real updated fields. Unvisited vertices keep their
logical parent and depth through that write. -/
namespace DynamicLexBFS.OrdinaryBFSLayerTrace
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSInsertionScan OrdinaryBFSParentBody
open OrdinaryBFSScanLocality OrdinaryBFSCountedChildren
variable {α : Type} [DecidableEq α]

structure ScannedChild (succ : α → List α) (r owner q : α) (lvl : Nat) (base : Numbering α)
    (done : List α) (before after : State α) : Prop where
  ready : Ready r base done before
  fresh : q ∉ done
  stored : after.tree.level q = some lvl
  scan : ∃ out, scanRow (place before.numbering q) after.tree.level after.tree.parent
    owner q lvl before.queues (succ q) = some out ∧ after.queues = out.queues
  parent : ∀ v, v ≠ q → VirtualTree.parent r after.tree v = VirtualTree.parent r before.tree v
  level : ∀ v, v ≠ q → after.tree.level v = before.tree.level v
  editedTree : after.tree = (OrdinaryBFSChildEdit.edit r before.tree owner q lvl
    (decide (q ∈ bucket before.queues.here owner)) (before.queues.monitor q)).1

inductive Trace (succ : α → List α) (r owner : α) (lvl : Nat) (base : Numbering α) :
    List α → List α → State α → State α → Prop
  | empty {done before after} (same : after = before) :
      Trace succ r owner lvl base done [] before after
  | step {done q xs before middle after}
      (scanned : ScannedChild succ r owner q lvl base done before middle)
      (rest : Trace succ r owner lvl base (done ++ [q]) xs middle after) :
      Trace succ r owner lvl base done (q::xs) before after

theorem emission_scan (succ : α → List α) (r owner q : α) (lvl : Nat) (s : State α) (out : Result α)
    (needed : q ∈ bucket s.queues.here owner ∨ s.queues.monitor q = true)
    (run : emitChild succ r owner q lvl s = some out) :
    ∃ scan, scanRow (place s.numbering q) out.state.tree.level out.state.tree.parent
      owner q lvl s.queues (succ q) = some scan ∧ out.state.queues = scan.queues := by
  let picked := decide (q ∈ bucket s.queues.here owner)
  let watched := s.queues.monitor q
  let changed := OrdinaryBFSChildEdit.edit r s.tree owner q lvl picked watched
  let n := place s.numbering q
  change (if (picked || watched) = true then
    (scanRow n changed.1.level changed.1.parent owner q lvl s.queues (succ q)).map
      (fun item => (⟨⟨changed.1,n,item.queues⟩,1,item.inspected,changed.2⟩ : Result α))
    else some ⟨⟨changed.1,n,s.queues⟩,1,0,changed.2⟩) = some out at run
  have active : (picked || watched) = true := by
    simpa only [picked,watched,Bool.or_eq_true,decide_eq_true_eq] using needed
  rw [ite_eq_left active] at run
  cases observed : scanRow n changed.1.level changed.1.parent owner q lvl s.queues (succ q) with
  | none => simp [observed] at run
  | some scan =>
    simp only [observed,Option.map_some,Option.some.injEq] at run
    subst out
    exact ⟨scan,observed,rfl⟩

theorem traced_unvisited (succ : α → List α) (r owner : α) (lvl : Nat) (base : Numbering α)
    (done xs : List α) (s t : State α) (trace : Trace succ r owner lvl base done xs s t)
    (v : α) (outside : v ∉ xs) :
    VirtualTree.parent r t.tree v = VirtualTree.parent r s.tree v ∧ t.tree.level v = s.tree.level v := by
  induction trace with
  | empty same => rw [same]; exact ⟨rfl,rfl⟩
  | step hit rest ih =>
    have other := fun eq => outside (List.mem_cons.mpr (Or.inl eq))
    have frame := ih (fun mem => outside (List.mem_cons_of_mem _ mem))
    exact ⟨frame.1.trans (hit.parent v other),frame.2.trans (hit.level v other)⟩

end DynamicLexBFS.OrdinaryBFSLayerTrace
