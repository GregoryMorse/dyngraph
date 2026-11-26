module
public import OrdinaryBFSDeletionPublication

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Count three resident indexes, the certificate, and the
temporary buffers together during deletion. The same arithmetic
applies to a changing prescan table and to the fixed table in cleanup. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionJointRecords
open OrdinaryBFSGraphEdit OrdinaryBFSIndexedCandidateRows OrdinaryBFSNumberingSweep
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSChildFamilyStorage OrdinaryBFSDeletionRepairSpace
open OrdinaryBFSDeletionCleanupSpace OrdinaryBFSDeletionDispatch
open OrdinaryBFSIndexedIncoming OrdinaryBFSPrescanEntrySpace OrdinaryBFSIndexedPrescan
variable {α : Type} [DecidableEq α]

def DeletionRecords (graph : GraphIndex α) (candidates : Index α) (n m : Nat)
    (children roots : OwnedChildLists.Heap α) (numbering : Numbering α) (ends : Array Nat)
    (log buffers : Nat) : Prop :=
  ∃ (forward backward pending : Keys α) (child root : List (OwnedChildLists.Address α)),
    Covers graph.successor forward ∧ Covers graph.predecessor backward ∧ Covers candidates pending ∧
    DefaultOutside children child ∧ DefaultOutside roots root ∧
    forward.size+backward.size+pending.size+child.length+root.length+numbering.indexSize+numbering.readSize+
      ends.size+log+buffers+vertexTableSlots n ≤ 35*n+6*m+1

omit [DecidableEq α] in
theorem joint_records (graph : GraphIndex α) (candidates : Index α) (n m : Nat)
    (forward : TableFits graph.successor n m) (backward : TableFits graph.predecessor n m)
    (pending : TableFits candidates n m) (children roots : OwnedChildLists.Heap α)
    (tree : Fits children roots (4*n+1)) (numbering : Numbering α)
    (index : numbering.indexSize ≤ n) (inverse : numbering.readSize ≤ n)
    (ends : Array Nat) (boundary : ends.size ≤ n) (log buffers : Nat) (journal : log ≤ n) (localFit : buffers ≤ 12*n) :
    DeletionRecords graph candidates n m children roots numbering ends log buffers := by
  obtain ⟨a,ap,aLinks,aPairs,ha,ha'⟩ := forward
  obtain ⟨b,bp,bLinks,bPairs,hb,hb'⟩ := backward
  obtain ⟨c,cp,cLinks,cPairs,hc,hc'⟩ := pending
  obtain ⟨child,root,childCover,rootCover,links⟩ := tree
  exact ⟨⟨a,ap⟩,⟨b,bp⟩,⟨c,cp⟩,child,root,⟨aLinks,aPairs⟩,⟨bLinks,bPairs⟩,⟨cLinks,cPairs⟩,childCover,rootCover,by
    simp only [Keys.size,vertexTableSlots]; omega⟩

omit [DecidableEq α] in
theorem fits_with_one (children roots : OwnedChildLists.Heap α) (n : Nat)
    (fits : Fits children roots (4*n)) : Fits children roots (4*n+1) := by
  obtain ⟨child,root,childCover,rootCover,cap⟩ := fits
  exact ⟨child,root,childCover,rootCover,by omega⟩

structure PrescanResident (graph : GraphIndex α) (tree : VirtualTree.State α)
    (numbering : Numbering α) (ends : Array Nat) (n m : Nat) : Prop where
  forward : TableFits graph.successor n m
  backward : TableFits graph.predecessor n m
  links : Fits tree.children tree.roots (4*n)
  index : numbering.indexSize ≤ n
  inverse : numbering.readSize ≤ n
  boundary : ends.size ≤ n

inductive IncomingRecords (old : OrdinaryBFSState.State α) (top q : α) (n m : Nat)
    (graph : GraphIndex α) (tree : VirtualTree.State α) (numbering : Numbering α) (ends : Array Nat)
    (localSlots : Nat) : Buffer α → List α → Prop where
  | stop {s} (capacity : DeletionRecords graph s.table n m tree.children tree.roots numbering ends s.reverseLog.length localSlots) :
      IncomingRecords old top q n m graph tree numbering ends localSlots s []
  | visit {s p rest}
      (capacity : DeletionRecords graph s.table n m tree.children tree.roots numbering ends s.reverseLog.length localSlots)
      (tail : IncomingRecords old top q n m graph tree numbering ends localSlots (predecessor old old.order.length top q s p).1 rest) :
      IncomingRecords old top q n m graph tree numbering ends localSlots s (p::rest)

theorem incoming_records (old : OrdinaryBFSState.State α) (top q : α) (n m : Nat)
    (graph : GraphIndex α) (tree : VirtualTree.State α) (numbering : Numbering α) (ends : Array Nat)
    (fixed : PrescanResident graph tree numbering ends n m) (localSlots : Nat) (localFit : localSlots ≤ 12*n)
    (seed : Buffer α) (row : List α) (trace : IncomingFits old top q n m seed row) (log : seed.reverseLog.length ≤ n) :
    IncomingRecords old top q n m graph tree numbering ends localSlots seed row := by
  have records (s : Buffer α) (table : TableFits s.table n m) (journal : s.reverseLog.length ≤ n) :=
    joint_records graph s.table n m fixed.forward fixed.backward table tree.children tree.roots
      (fits_with_one _ _ n fixed.links) numbering fixed.index fixed.inverse ends fixed.boundary _ _ journal localFit
  induction trace with
  | stop fit => exact .stop (records _ fit log)
  | @visit s p rest current trace ih =>
    have still : (predecessor old old.order.length top q s p).1.reverseLog = s.reverseLog := by
      unfold predecessor
      split <;> rfl
    exact .visit (records _ current log) (ih (by rw [still]; exact log))

inductive CleanupRecords (r : α) (graph : GraphIndex α) (candidates : Index α) (ends : Array Nat) (n m : Nat) :
    List α → Body α → Body α → Prop where
  | stop {s} (fit : DeletionRecords graph candidates n m s.tree.children s.tree.roots s.numbering ends n 0) :
      CleanupRecords r graph candidates ends n m [] s s
  | keep {v rest s out}
      (fit : DeletionRecords graph candidates n m s.tree.children s.tree.roots s.numbering ends n 0)
      (flag : s.unreachable v = false) (tail : CleanupRecords r graph candidates ends n m rest s out) :
      CleanupRecords r graph candidates ends n m (v::rest) s out
  | drop {v rest s out}
      (fit : DeletionRecords graph candidates n m s.tree.children s.tree.roots s.numbering ends n 0)
      (flag : s.unreachable v = true)
      (temporary : DeletionRecords graph candidates n m (OwnedChildLists.append s.tree.children r v).1 s.tree.roots
        s.numbering ends n 0)
      (tail : CleanupRecords r graph candidates ends n m rest (OrdinaryBFSDeletionCleanupCharge.eraseCounted r s v).1 out) :
      CleanupRecords r graph candidates ends n m (v::rest) s out

theorem cleanup_records (r : α) (graph : GraphIndex α) (candidates : Index α) (ends : Array Nat) (n m : Nat)
    (forward : TableFits graph.successor n m) (backward : TableFits graph.predecessor n m)
    (pending : TableFits candidates n m) (boundary : ends.size ≤ n) (log : List α) (s out : Body α)
    (trace : CleanupStates r n log s out) : CleanupRecords r graph candidates ends n m log s out := by
  have records (s : Body α) (log : List α) (fit : CleanupFits n log s) :=
    joint_records graph candidates n m forward backward pending s.tree.children s.tree.roots
      (fits_with_one _ _ n fit.1) s.numbering fit.2.1 fit.2.2.1 ends boundary n 0 (Nat.le_refl _) (Nat.zero_le _)
  induction trace with
  | stop fit => exact .stop (records _ _ fit)
  | keep fit flag _ ih => exact .keep (records _ _ fit) flag ih
  | drop fit flag temporary _ ih =>
    exact .drop (records _ _ fit) flag (joint_records graph candidates n m forward backward pending _ _ temporary
      _ fit.2.1 fit.2.2.1 ends boundary n 0 (Nat.le_refl _) (Nat.zero_le _)) ih

end DynamicLexBFS.OrdinaryBFSDeletionJointRecords
