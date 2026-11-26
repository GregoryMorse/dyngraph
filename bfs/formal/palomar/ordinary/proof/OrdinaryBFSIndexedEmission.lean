module
public import OrdinaryBFSIndexedInsertionScan
public import OrdinaryBFSParentBody
public import OrdinaryBFSTreeUnits

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24 and BFS:revised:accounting. Compose the constant-time
promotion lookup and indexed successor scan with the actual tree
edit and numbered write of a child emission. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedEmission
open OrdinaryBFSParentBody OrdinaryBFSNumberingSweep OrdinaryBFSChildEdit
open OrdinaryBFSIndexedInsertionQueues OrdinaryBFSIndexedInsertionScan OrdinaryBFSInsertionRowIndex
open OrdinaryBFSInsertionQueues OrdinaryBFSInsertionScan
variable {α : Type} [DecidableEq α]

structure IndexedBody (α : Type) where
  tree : VirtualTree.State α
  numbering : Numbering α
  queues : Indexed α

structure BodyMatch (s : IndexedBody α) (old : State α) : Prop where
  tree : s.tree = old.tree
  numbering : s.numbering = old.numbering
  queues : Refines s.queues old.queues

structure IndexedEmission (α : Type) where
  body : IndexedBody α
  adjacency : Nat
  units : Nat

def emitIndexed (succ : α → List α) (r owner v : α) (lvl : Nat) (s : IndexedBody α) :
    Option (IndexedEmission α) :=
  let promoted := s.queues.here.table.seen (owner,v)
  let watched := s.queues.monitor v
  let next := edit r s.tree owner v lvl promoted watched
  let numbers := place s.numbering v
  if promoted || watched then
    (scanIndexed numbers next.1.level next.1.parent owner v lvl s.queues (succ v)).map fun scan =>
      ⟨⟨next.1,numbers,scan.queues⟩,scan.inspected,next.2+24+scan.units⟩
  else some ⟨⟨next.1,numbers,s.queues⟩,0,next.2+24⟩

theorem edit_units (r owner v : α) (lvl : Nat) (s : VirtualTree.State α) (promoted watched : Bool) :
    (edit r s owner v lvl promoted watched).2 ≤ 36 := by
  unfold edit
  split
  · change 2 ≤ 36
    decide
  · split
    · exact OrdinaryBFSTreeUnits.reparent_units r owner v s
    · change 0 ≤ 36
      decide

theorem emit_refines_cost (succ : α → List α) (r owner v : α) (lvl : Nat) (s : IndexedBody α)
    (old : State α) (model : BodyMatch s old) (marked : Marked old.queues)
    (out : Result α) (ran : emitChild succ r owner v lvl old = some out) :
    ∃ indexed, emitIndexed succ r owner v lvl s = some indexed ∧
      BodyMatch indexed.body out.state ∧ Marked out.state.queues ∧ out.childVisits = 1 ∧
      indexed.adjacency = out.adjacencyVisits ∧ indexed.units ≤ 61+48*out.adjacencyVisits ∧
      Pays s.queues indexed.body.queues indexed.units := by
  let promoted := decide (v ∈ bucket old.queues.here owner)
  let watched := old.queues.monitor v
  let changed := edit r old.tree owner v lvl promoted watched
  have editBound : changed.2 ≤ 36 := edit_units r owner v lvl old.tree promoted watched
  let numbers := place old.numbering v
  have present := membership_lookup s.queues.here old.queues.here owner v model.queues.here
  have promotedMatches : s.queues.here.table.seen (owner,v) = promoted := by
    cases seen : s.queues.here.table.seen (owner,v) with
    | true => simp [promoted,present.mp seen]
    | false =>
      have absent : v ∉ bucket old.queues.here owner := by
        intro hit
        have was := present.mpr hit
        rw [seen] at was
        cases was
      simp [promoted,absent]
  change (if (promoted || watched) = true then
      (scanRow numbers changed.1.level changed.1.parent owner v lvl old.queues (succ v)).map (fun search =>
        (⟨⟨changed.1,numbers,search.queues⟩,1,search.inspected,changed.2⟩ : Result α))
      else some ⟨⟨changed.1,numbers,old.queues⟩,1,0,changed.2⟩) = some out at ran
  have meteredForm : emitIndexed succ r owner v lvl s =
      if (promoted || watched) = true then
        (scanIndexed numbers changed.1.level changed.1.parent owner v lvl s.queues (succ v)).map (fun scan =>
          ⟨⟨changed.1,numbers,scan.queues⟩,scan.inspected,changed.2+24+scan.units⟩)
      else some ⟨⟨changed.1,numbers,s.queues⟩,0,changed.2+24⟩ := by
    simp only [emitIndexed,promotedMatches,model.queues.monitor,model.tree,model.numbering]
    rfl
  by_cases scans : (promoted || watched) = true
  · cases searched : scanRow numbers changed.1.level changed.1.parent owner v lvl old.queues (succ v) with
    | none =>
      simp only [ite_eq_left scans,searched,Option.map_none,reduceCtorEq] at ran
    | some search =>
      have shape : (⟨⟨changed.1,numbers,search.queues⟩,1,search.inspected,changed.2⟩ : Result α) = out := by
        simpa only [ite_eq_left scans,searched,Option.map_some,Option.some.injEq] using ran
      subst out
      obtain ⟨metered,executed,related,scanMarked,inspected,count,units,pays⟩ := scan_refines_cost numbers changed.1.level
        changed.1.parent owner v lvl s.queues old.queues model.queues marked (succ v) search searched
      refine ⟨⟨⟨changed.1,numbers,metered.queues⟩,metered.inspected,changed.2+24+metered.units⟩,?_,
        ⟨rfl,rfl,related⟩,scanMarked,rfl,inspected,?_,?_⟩
      · simp only [meteredForm,ite_eq_left scans,executed,Option.map_some]
      · change changed.2+24+metered.units ≤ 61+48*search.inspected
        omega
      · change Pays s.queues metered.queues (changed.2+24+metered.units)
        exact pays_weaken pays (by omega)
  · have shape : (⟨⟨changed.1,numbers,old.queues⟩,1,0,changed.2⟩ : Result α) = out := by
      simpa only [ite_eq_right scans,Option.some.injEq] using ran
    subst out
    refine ⟨⟨⟨changed.1,numbers,s.queues⟩,0,changed.2+24⟩,?_,⟨rfl,rfl,model.queues⟩,marked,rfl,rfl,?_,pays_same _ _⟩
    · simp only [meteredForm,ite_eq_right scans]
    · change changed.2+24 ≤ 61+48*0
      omega

end DynamicLexBFS.OrdinaryBFSIndexedEmission
