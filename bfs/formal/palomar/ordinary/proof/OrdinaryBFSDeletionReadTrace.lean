module
public import OrdinaryBFSDeletionCost
public import OrdinaryBFSDeletionFootprint

@[expose] public section

set_option autoImplicit false

/-! BFS:27, BFS:37 and BFS:revised:accounting. The deletion prescan reads
the post-edit incoming rows of the old subtree in traversal order. Each
non-skipped entry follows the actual old parent pointers. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionReadTrace
open OrdinaryBFSDeletionCost OrdinaryBFSDeletionAncestor OrdinaryBFSDeletionPrescan
open OrdinaryBFSIndexedIncoming OrdinaryBFSIndexedPrescan OrdinaryBFSMeteredPrescan
open OrdinaryBFSDeletionLinkedScan OrdinaryBFSFirstLayerTree OrdinaryBFSState OrdinaryBFSNumberingSweep
open OrdinaryBFSDeletionControl OrdinaryBFSMeteredRepair OrdinaryBFSDeletionDispatch OrdinaryBFSRowCounts
variable {α : Type} [DecidableEq α]

def pointerKeys (parent : α → Option α) (top : α) : Nat → α → List α
  | 0, _ => []
  | n+1, v => if v = top then [] else v ::
    match parent v with
    | none => []
    | some p => pointerKeys parent top n p

theorem pointer_count (parent : α → Option α) (top : α) (fuel : Nat) (v : α) :
    (pointerKeys parent top fuel v).length = (ancestor parent top fuel v).2 := by
  induction fuel generalizing v with
  | zero => rfl
  | succ n ih =>
    by_cases same : v = top
    · simp [ancestor,pointerKeys,same]
    · cases read : parent v with
      | none => simp [ancestor,pointerKeys,same,read]
      | some _ => simp [ancestor,pointerKeys,same,read,ih]

def candidateKeys (parent : α → Option α) (bound : Nat) (top q z : α) : List α :=
  if z = q ∨ parent z = none then [] else pointerKeys parent top bound z

theorem incoming_key_count (old : State α) (bound : Nat) (top q : α) (s : Buffer α) (row : List α) :
    (row.flatMap (candidateKeys old.parent bound top q)).length = (incoming old bound top q s row).2.ancestorReads := by
  induction row generalizing s with
  | nil => rfl
  | cons z rest ih =>
    simp only [List.flatMap_cons,List.length_append,incoming,plus]
    rw [ih (predecessor old bound top q s z).1]
    by_cases skip : z = q ∨ old.parent z = none
    · simp [candidateKeys,predecessor,skip]
    · simp [candidateKeys,predecessor,skip,pointer_count]

def scannedArcs (pred : α → List α) (visits : List (α × α)) : List (α × α) :=
  visits.flatMap fun pair => (pred pair.2).map fun z => (z,pair.2)

def scannedPointers (parent : α → Option α) (bound : Nat) (top : α)
    (pred : α → List α) (visits : List (α × α)) : List α :=
  visits.flatMap fun pair => (pred pair.2).flatMap (candidateKeys parent bound top pair.2)

omit [DecidableEq α] in
theorem scanned_arc_count (pred : α → List α) (visits : List (α × α)) :
    (scannedArcs pred visits).length = (visits.map (fun p => (pred p.2).length)).sum := by
  induction visits with
  | nil => rfl
  | cons p rest ih =>
    change ((pred p.2).map (fun z => (z,p.2)) ++ scannedArcs pred rest).length = _
    simp [ih]

theorem prescan_key_count (old : State α) (bound : Nat) (top : α) (pred : α → List α)
    (s : Buffer α) (visits : List (α × α)) :
    (scannedPointers old.parent bound top pred visits).length =
      (runIndexed old bound top pred s visits).2.ancestorReads := by
  induction visits generalizing s with
  | nil => rfl
  | cons p rest ih =>
    simp only [scannedPointers,List.flatMap_cons,List.length_append,runIndexed,plus]
    rw [←ih (visitIndexed old bound top pred s p).1]
    exact congrArg (fun n => n + (scannedPointers old.parent bound top pred rest).length)
      (incoming_key_count old bound top p.2 s (pred p.2))

theorem prescan_reads (old : State α) (r x y : α) (tree : VirtualTree.State α)
    (linked : Linked r old tree) (sizes : α → Nat) (sized : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (visits : List (α × α)) (scan : MeteredScan α)
    (walk : linkedWalk r tree sizes x y old.order.length = some visits)
    (ran : linkedMetered old r tree sizes old.order.length x y pred = some scan) :
    (scannedArcs pred visits).length = scan.data.2.examined ∧
      (scannedPointers old.parent old.order.length y pred visits).length = scan.data.2.ancestorReads := by
  have walked := (linked_walk_eq r old tree linked sizes sized x y old.order.length).symm.trans walk
  let seed : Buffer α := ⟨OrdinaryBFSIndexedCandidateRows.empty,fun _ => false,fun _ => false,[]⟩
  obtain ⟨out,checked,data,_,_⟩ :=
    scan_from_walk old r tree linked sizes sized old.order.length y pred old.order.length seed _ visits walked
  have same : out = scan := Option.some.inj (checked.symm.trans ran)
  subst out
  rw [data]
  exact ⟨(scanned_arc_count pred visits).trans ((run_refines old old.order.length y pred seed visits
    (fun _ => []) OrdinaryBFSIndexedCandidateRows.empty_represents rfl).2.2.1.symm),
    prescan_key_count old old.order.length y pred seed visits⟩

theorem metered_ancestor_count (old : State α) (r x y : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (ends : Array Nat) (cached : Numbering α) (pred : α → List α) (out : MeteredReturn α)
    (ran : deleteMetered old r tree sizes ends cached x y pred = some out)
    (scan : MeteredScan α) (walked : linkedMetered old r tree sizes cached.readSize x y pred = some scan)
    (active : ∃ body ends, out.value = .repaired body ends) : out.work.ancestorReads = scan.data.2.ancestorReads := by
  cases dx : tree.level x with
  | none => simp [deleteMetered,prepareMetered,dx] at ran; rw [←ran] at active; simp [inactive] at active
  | some depth =>
    cases dy : tree.level y with
    | none => simp [deleteMetered,prepareMetered,dx,dy] at ran; rw [←ran] at active; simp [inactive] at active
    | some _ =>
      by_cases cut : VirtualTree.parent r tree y = some x
      · cases interval : storedWindow ends r x (depth+1) with
        | none => simp [deleteMetered,prepareMetered,dx,dy,cut,walked,interval] at ran
        | some w =>
          let body : Body α := ⟨(VirtualEdges.removeEdge r tree x y).1,moveCounts sizes (some x) none,
            {cached with next := w.write},fun _ => false,scan.data.1.unreachable⟩
          let start : Sweep α := ⟨body,w,depth+1,ends⟩
          have branch : prepareMetered old r tree sizes ends cached x y pred =
              some (.repair scan start ((VirtualEdges.removeEdge r tree x y).2+sizeChangeUnits (some x) none+44)) := by
            simp [prepareMetered,dx,dy,cut,walked,interval,start,body]
          cases fixed : repairMetered r scan.data.1.monitor scan.data.1.table (remaining start+1) start with
          | none => simp [deleteMetered,branch,fixed] at ran
          | some _ => simp [deleteMetered,branch,fixed] at ran; rw [←ran]
      · simp [deleteMetered,prepareMetered,dx,dy,cut] at ran; rw [←ran] at active; simp [inactive] at active

end DynamicLexBFS.OrdinaryBFSDeletionReadTrace
