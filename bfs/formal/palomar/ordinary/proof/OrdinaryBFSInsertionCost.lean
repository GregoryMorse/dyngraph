module
public import OrdinaryBFSIndexedActiveInsertion

@[expose] public section

set_option autoImplicit false

/-! BFS:21–25 and BFS:revised:accounting. Close the scratch of the very
insertion that produces the checked state. The counter for cleared keys
includes all earlier row-store rotations. In the unit-dictionary word
RAM, charge 32 units per recorded key for building and linking the log
cell, reading and dropping it at release, and erasing the indexed entry.
The bounded prefix copy at a row append uses at most two cells per key.
The extra 24 units cover entry to and exit from the three final clear
passes and their scalar control. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionCost
open OrdinaryBFSIndexedActiveInsertion OrdinaryBFSIndexedInsertionQueues OrdinaryBFSIndexedInsertionSuffix
open OrdinaryBFSIndexedEmission OrdinaryBFSNumberingSweep OrdinaryBFSFirstLayerTree
open OrdinaryBFSState OrdinaryBFSInsertionEntry OrdinaryBFSInsertionWindow Completion
variable {α : Type} [DecidableEq α]

def releaseScratch (s : Suffix α) : Suffix α :=
  let closed := closeIndexed s.run.body.queues
  {s with run := {s.run with
    body := {s.run.body with queues := closed}
    units := s.run.units+32*closed.retired+24}}

def WorkBound (s : Suffix α) : Prop :=
  s.run.units ≤ 4096*(1+s.run.parents+s.run.children+s.run.adjacency+s.levels+s.edits)

structure ReturnedMatch (s : Suffix α) (old : ActiveReturn α) : Prop where
  tree : s.run.body.tree = old.body.tree
  numbering : s.run.body.numbering = old.body.numbering
  sizes : s.run.sizes = old.sizes
  exit : s.exit = old.exit
  reclaimed : Closed s.run.body.queues
  budget : WorkBound s

theorem release_refines (s : Suffix α) (old : ActiveReturn α) (related : BodyMatch s.run.body old.body)
    (sizes : s.run.sizes = old.sizes) (exit : s.exit = old.exit) (core : PhaseBudget s 112)
    (paid : journalTotal s.run.body.queues ≤ 9+s.run.units) : ReturnedMatch (releaseScratch s) old := by
  let closed := closeIndexed s.run.body.queues
  obtain ⟨empty,exactCount⟩ := close_refines s.run.body.queues old.body.queues related.queues
  refine ⟨related.tree,related.numbering,sizes,exit,empty,?_⟩
  unfold PhaseBudget at core
  change s.run.units+32*closed.retired+24 ≤
    4096*(1+s.run.parents+s.run.children+s.run.adjacency+s.levels+s.edits)
  have retired : closed.retired = journalTotal s.run.body.queues := exactCount
  omega

def finalize : InsertWork α → InsertWork α
  | .unchanged units => .unchanged units
  | .repaired run => .repaired (releaseScratch run)

def insertMetered (succ : α → List α) (r : α) (tree : VirtualTree.State α) (cached : Numbering α)
    (sizes : α → Nat) (ends : Array Nat) (x y : α) (fuel : Nat) : Option (InsertWork α) :=
  (insertIndexed succ r tree cached sizes ends x y fuel).map finalize

def FinalMatch (out : InsertWork α) (reference : OrdinaryBFSInsertionEntry.Result α) : Prop :=
  match out, reference with
  | .unchanged units,.unchanged => units = 16
  | .repaired ret,.repaired old => ReturnedMatch ret old
  | _,_ => False

theorem finalized_matches (raw : InsertWork α) (old : OrdinaryBFSInsertionEntry.Result α)
    (rel : InsertMatch raw old) : FinalMatch (finalize raw) old := by
  cases raw <;> cases old
  · exact rel
  · exact rel
  · exact rel
  · obtain ⟨body,sizes,exit,budget,paid⟩ := rel
    exact release_refines _ _ body sizes exit budget paid

theorem insert_full_work (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (cached : Numbering α) (positions : cached = fromState old cached.next)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (stored : ∀ k, ends[k]? = old.ends k) (x y : α) (fuel : Nat) (V : List α)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (inUniverse : ∀ v, Reachable (Dynamic.update true E x y) r v → v ∈ V) (room : V.length+1 ≤ fuel) :
    ∃ checked, insertMetered succ r tree cached sizes ends x y fuel = some checked ∧
      ((FinalMatch checked .unchanged ∧ Valid (Dynamic.update true E x y) r old) ∨
        ∃ out target w done, FinalMatch checked (.repaired out) ∧ window old r x target = some w ∧
          Returned (Dynamic.update true E x y) r old w.write out done) := by
  obtain ⟨raw,run,either⟩ := insert_core_complete E succ r old valid tree linked cached positions sizes counts ends stored
    x y fuel V successors inUniverse room
  refine ⟨finalize raw,by simp [insertMetered,run],?_⟩
  rcases either with ⟨idle,stillValid⟩ | ⟨out,target,w,done,active,windowRead,returned⟩
  · exact Or.inl ⟨finalized_matches raw .unchanged idle,stillValid⟩
  · exact Or.inr ⟨out,target,w,done,finalized_matches raw (.repaired out) active,windowRead,returned⟩

end DynamicLexBFS.OrdinaryBFSInsertionCost
