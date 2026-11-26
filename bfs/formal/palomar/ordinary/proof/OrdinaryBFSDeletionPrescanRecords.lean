module
public import OrdinaryBFSDeletionJointRecords

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Apply the deletion count at actual predecessor visits and
while the indexed prescan builds its next frontier. The current frontier
remains live alongside any predecessor row or frontier-builder buffers. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionPrescanRecords
open OrdinaryBFSDeletionJointRecords OrdinaryBFSPrescanEntrySpace OrdinaryBFSPrescanPhaseSpace
open OrdinaryBFSGraphEdit OrdinaryBFSNumberingSweep OrdinaryBFSIndexedIncoming OrdinaryBFSIndexedPrescan
open OrdinaryBFSMeteredPrescan OrdinaryBFSIndexedCandidateRows
variable {α : Type} [DecidableEq α]

def PrescanAt (graph : GraphIndex α) (tree : VirtualTree.State α) (numbering : Numbering α)
    (ends : Array Nat) (n m localSlots : Nat) (s : Buffer α) : Prop :=
  DeletionRecords graph s.table n m tree.children tree.roots numbering ends s.reverseLog.length localSlots

omit [DecidableEq α] in
theorem prescan_at (graph : GraphIndex α) (tree : VirtualTree.State α) (numbering : Numbering α)
    (ends : Array Nat) (n m localSlots : Nat) (s : Buffer α) (fixed : PrescanResident graph tree numbering ends n m)
    (candidate : TableFits s.table n m) (log : s.reverseLog.length ≤ n) (bufferFit : localSlots ≤ 12*n) :
    PrescanAt graph tree numbering ends n m localSlots s :=
  joint_records graph s.table n m fixed.forward fixed.backward candidate tree.children tree.roots
    (fits_with_one _ _ n fixed.links) numbering fixed.index fixed.inverse ends fixed.boundary _ _ log bufferFit

inductive VisitRecords (old : OrdinaryBFSState.State α) (top : α) (pred : α → List α) (n m front : Nat)
    (graph : GraphIndex α) (tree : VirtualTree.State α) (numbering : Numbering α) (ends : Array Nat) :
    Buffer α → List (α × α) → Prop where
  | stop {s} (fit : PrescanAt graph tree numbering ends n m front s) :
      VisitRecords old top pred n m front graph tree numbering ends s []
  | visit {s p rest}
      (row : IncomingRecords old top p.2 n m graph tree numbering ends (front+(pred p.2).length) s (pred p.2))
      (tail : VisitRecords old top pred n m front graph tree numbering ends
        (visitIndexed old old.order.length top pred s p).1 rest) :
      VisitRecords old top pred n m front graph tree numbering ends s (p::rest)

theorem visits_records (old : OrdinaryBFSState.State α) (top : α) (pred : α → List α) (n m front : Nat)
    (graph : GraphIndex α) (tree : VirtualTree.State α) (numbering : Numbering α) (ends : Array Nat)
    (fixed : PrescanResident graph tree numbering ends n m) (frontFit : front ≤ n)
    (s : Buffer α) (layer : List (α × α)) (trace : VisitFits old top pred n m s layer) :
    let next := (runIndexed old old.order.length top pred s layer).1
    VisitRecords old top pred n m front graph tree numbering ends s layer ∧
      TableFits next.table n m ∧ next.reverseLog.length ≤ n := by
  induction trace with
  | stop table log => exact ⟨.stop (prescan_at graph tree numbering ends n m front _ fixed table log (by omega)),table,log⟩
  | next incoming row log _ ih =>
    obtain ⟨later,table,retained⟩ := ih
    exact ⟨.visit (incoming_records old top _ n m graph tree numbering ends fixed _ (by omega) _ _ incoming log) later,
      table,retained⟩

inductive FrontierRecords (r : α) (tree : VirtualTree.State α) (sizes : α → Nat) (n m front : Nat)
    (graph : GraphIndex α) (numbering : Numbering α) (ends : Array Nat) (s : Buffer α) : Nat → List (α × α) → Prop where
  | stop {saved} (fit : PrescanAt graph tree numbering ends n m (front+saved) s) :
      FrontierRecords r tree sizes n m front graph numbering ends s saved []
  | visit {saved p rest row units next}
      (read : readLinks (OrdinaryBFSDeletionLinkedScan.childHeap r tree p.2) p.2 (sizes p.2)
        (OwnedChildLists.sentinel p.2) = some (row,units))
      (ran : nextMetered r tree sizes rest = some next)
      (fit : PrescanAt graph tree numbering ends n m (front+saved+row.length+next.pairs.length+row.length) s)
      (tail : FrontierRecords r tree sizes n m front graph numbering ends s (saved+row.length) rest) :
      FrontierRecords r tree sizes n m front graph numbering ends s saved (p::rest)

theorem frontier_records (r : α) (tree : VirtualTree.State α) (sizes : α → Nat) (n m front : Nat)
    (graph : GraphIndex α) (numbering : Numbering α) (ends : Array Nat) (s : Buffer α)
    (fixed : PrescanResident graph tree numbering ends n m) (frontFit : front ≤ n)
    (table : TableFits s.table n m) (log : s.reverseLog.length ≤ n)
    (saved : Nat) (layer : List (α × α)) (trace : FrontierLists r tree sizes n saved layer) :
    FrontierRecords r tree sizes n m front graph numbering ends s saved layer := by
  induction trace with
  | stop fit => exact .stop (prescan_at graph tree numbering ends n m _ s fixed table log (by omega))
  | next read ran fit _ ih => exact .visit read ran (prescan_at graph tree numbering ends n m _ s fixed table log (by omega)) ih

inductive PrescanRecords (old : OrdinaryBFSState.State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (top : α) (pred : α → List α) (n m : Nat) (graph : GraphIndex α) (numbering : Numbering α) (ends : Array Nat) :
    Nat → Buffer α → List (α × α) → Prop where
  | stop {fuel s} (fit : PrescanAt graph tree numbering ends n m 0 s) :
      PrescanRecords old r tree sizes top pred n m graph numbering ends fuel s []
  | visit {fuel s p rest next}
      (visits : VisitRecords old top pred n m (p::rest).length graph tree numbering ends s (p::rest))
      (ran : nextMetered r tree sizes (p::rest) = some next)
      (frontier : FrontierRecords r tree sizes n m (p::rest).length graph numbering ends
        (runIndexed old old.order.length top pred s (p::rest)).1 0 (p::rest))
      (tail : PrescanRecords old r tree sizes top pred n m graph numbering ends fuel
        (runIndexed old old.order.length top pred s (p::rest)).1 next.pairs) :
      PrescanRecords old r tree sizes top pred n m graph numbering ends (fuel+1) s (p::rest)

theorem prescan_records (old : OrdinaryBFSState.State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (top : α) (pred : α → List α) (n m : Nat) (graph : GraphIndex α) (numbering : Numbering α) (ends : Array Nat)
    (fixed : PrescanResident graph tree numbering ends n m) (fuel : Nat) (s : Buffer α) (layer : List (α × α))
    (trace : PrescanPhases old r tree sizes top pred n m fuel s layer) :
    PrescanRecords old r tree sizes top pred n m graph numbering ends fuel s layer := by
  induction trace with
  | stop table log => exact .stop (prescan_at graph tree numbering ends n m 0 _ fixed table log (Nat.zero_le _))
  | next entries ran buffers current _ ih =>
    obtain ⟨visits,table,log⟩ := visits_records old top pred n m _ graph tree numbering ends fixed current _ _ entries
    exact .visit visits ran (frontier_records r tree sizes n m _ graph numbering ends _ fixed current table log _ _ buffers) ih

end DynamicLexBFS.OrdinaryBFSDeletionPrescanRecords
