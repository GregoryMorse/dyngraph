module
public import OrdinaryBFSPaperHistory

@[expose] public section

set_option autoImplicit false

/-! BFS:13. Small examples of the actual metered ordinary BFS procedures.
For the internal replacement, one old descendant acquires an outside parent
and supplies the path that reaches the old head again. -/
namespace DynamicLexBFS.OrdinaryBFSUpdateWitnesses
open OrdinaryBFSInitializationCost OrdinaryBFSInsertionCost OrdinaryBFSIndexedActiveInsertion
open OrdinaryBFSDeletionCost OrdinaryBFSNumberingSweep OrdinaryBFSMixedStep
open Completion (Reachable)

theorem reached_region_has_entry {α : Type} (E : α → α → Bool) (r v : α) (region : α → Prop)
    (outside : ¬ region r) (reached : Reachable E r v) (inside : region v) :
    ∃ a b, ¬ region a ∧ region b ∧ E a b = true := by
  classical
  induction reached with
  | root => exact False.elim (outside inside)
  | @step p v _ edge ih =>
    by_cases preceding : region p
    · exact ih preceding
    · exact ⟨p,v,preceding,inside,edge⟩

abbrev Vertex := Fin 4

def incoming (rows : Vertex → List Vertex) (v : Vertex) : List Vertex :=
  (List.finRange 4).filter (fun u => decide (v ∈ rows u))

def emitShape (tree : VirtualTree.State Vertex) (numbers : Numbering Vertex) (count : Nat) :
    List (Option Vertex) × List (Option Vertex) :=
  ((List.range count).map fun i => numbers.read (i+1), (List.finRange 4).map (VirtualTree.parent 0 tree))

def outsideRows (attached : Bool) (u : Vertex) : List Vertex :=
  if u = 0 then (if attached then [1] else []) else
  if u = 1 then [2] else if u = 2 then [3] else []

def restoredRows (deleted alternative : Bool) (u : Vertex) : List Vertex :=
  if u = 0 then (if deleted then [2] else [1,2]) else
  if u = 1 then [3] else if u = 2 then (if alternative then [3] else []) else [1]

def readInsertion (before after : Vertex → List Vertex) : Option (List (Option Vertex) × List (Option Vertex)) := do
  let (c,_) ← initializeMetered before 0 (List.finRange 4)
  let .repaired out ← insertMetered after 0 c.tree (fromState c.view 1) c.sizes c.ends 0 1 5 | none
  return emitShape out.run.body.tree out.run.body.numbering out.exit.last

def readDeletion (before after : Vertex → List Vertex) : Option (List (Option Vertex) × List (Option Vertex)) := do
  let (c,_) ← initializeMetered before 0 (List.finRange 4)
  let result ← deleteMetered c.view 0 c.tree c.sizes c.ends (fromState c.view 1) 0 1 (incoming after)
  let .repaired body _ := result.value | none
  return emitShape body.tree body.numbering body.numbering.readSize

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem old_subtree_in_replacement_example :
    (initializeMetered (restoredRows false true) 0 (List.finRange 4)).map
      (fun pair => (pair.1.view.parent 1,pair.1.view.parent 3)) = some (some 0,some 1) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem insertion_connects_region :
    readInsertion (outsideRows false) (outsideRows true) = some ([some 0,some 1,some 2,some 3],[none,some 0,some 1,some 2]) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem deletion_disconnects_subtree :
    readDeletion (restoredRows false false) (restoredRows true false) = some ([some 0,some 2],[none,none,some 0,none]) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem deletion_reattaches_through_former_descendant :
    readDeletion (restoredRows false true) (restoredRows true true) = some ([some 0,some 2,some 3,some 1],[none,some 3,some 0,some 2]) := by
  decide +kernel

end DynamicLexBFS.OrdinaryBFSUpdateWitnesses
