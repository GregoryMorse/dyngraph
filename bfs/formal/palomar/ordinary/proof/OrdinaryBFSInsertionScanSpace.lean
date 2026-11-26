module
public import OrdinaryBFSInsertionQueueSpace
public import OrdinaryBFSIndexedInsertionScan

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. At every visit of an actual indexed
successor row, the live insertion journals and tables fit while the input
rows remain available. Rotation ties the same capacity invariant to the
actual traversal that clears the retired row store. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionScanSpace
open OrdinaryBFSIndexedInsertionScan OrdinaryBFSIndexedInsertionQueues OrdinaryBFSInsertionQueueSpace
open OrdinaryBFSInsertionScan OrdinaryBFSInsertionQueues OrdinaryBFSNumberingSweep
variable {α : Type} [DecidableEq α]

inductive ScanStates (numbering : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner child : α) (level n : Nat) : Indexed α → List α → Prop where
  | stop {s} (fit : QueueFits s n) : ScanStates numbering depth parent owner child level n s []
  | visit {s v rest next units} (fit : QueueFits s n)
      (offered : offerIndexed s numbering depth parent owner child v level = some (next,units))
      (tail : ScanStates numbering depth parent owner child level n next rest) :
      ScanStates numbering depth parent owner child level n s (v::rest)

theorem row_states (numbering : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner child : α) (level : Nat) (s : Indexed α) (q : Queues α) (model : Refines s q) (marked : Marked q)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (row : List α)
    (result : ScanResult α) (ran : scanRow numbering depth parent owner child level q row = some result) :
    ScanStates numbering depth parent owner child level vertices.length s row := by
  induction row generalizing s q result with
  | nil => exact .stop (queue_fits s q model vertices allVertices)
  | cons v rest ih =>
    cases tested : offer q numbering depth parent owner child v level with
    | none => simp [scanRow,tested] at ran
    | some next =>
      have preserved := (offer_preserves q next marked numbering depth parent owner child v level tested).1
      obtain ⟨actual,offered,checked,_,_⟩ :=
        offer_refines_cost s q model marked numbering depth parent owner child v level next tested
      cases scanned : scanRow numbering depth parent owner child level next rest with
      | none => simp [scanRow,tested,scanned] at ran
      | some out =>
        exact .visit (queue_fits s q model vertices allVertices) offered
          (ih actual.1 next checked preserved out scanned)

theorem actual_row_states (numbering : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner child : α) (level : Nat) (s : Indexed α) (q : Queues α) (model : Refines s q) (marked : Marked q)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (row : List α) (distinct : row.Nodup)
    (result : ScanResult α) (ran : scanRow numbering depth parent owner child level q row = some result) :
    ∃ out, scanIndexed numbering depth parent owner child level s row = some out ∧
      ScanStates numbering depth parent owner child level vertices.length s row ∧
      row.length ≤ vertices.length ∧ QueueFits out.queues vertices.length := by
  obtain ⟨out,actual,related,_,_⟩ := scan_refines_cost numbering depth parent owner child level s q model marked row result ran
  exact ⟨out,actual,row_states numbering depth parent owner child level s q model marked vertices allVertices row result ran,
    distinct.length_le_of_subset (fun v _ => allVertices v),queue_fits _ _ related vertices allVertices⟩

theorem rotation_states (s : Indexed α) (q : Queues α) (model : Refines s q)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) :
    QueueFits s vertices.length ∧ QueueFits (rotateIndexed s) vertices.length ∧
      ClearStages OrdinaryBFSInsertionScratchRows.erase OrdinaryBFSInsertionScratchRows.Covers s.here s.hereLog :=
  let fit := queue_fits s q model vertices allVertices
  ⟨fit,queue_fits _ _ (rotate_refines s q model) vertices allVertices,row_clear_stages _ _ fit.here⟩

theorem scan_prefix_fits (numbering : Numbering α) (depth : α → Option Nat) (parent : α → Option α)
    (owner child : α) (level n : Nat) (s : Indexed α) (passed remaining : List α)
    (trace : ScanStates numbering depth parent owner child level n s (passed ++ remaining))
    (out : MeteredRow α) (ran : scanIndexed numbering depth parent owner child level s passed = some out) :
    QueueFits out.queues n := by
  induction passed generalizing s out with
  | nil =>
    have same : (⟨s,0,1⟩ : MeteredRow α) = out := Option.some.inj ran
    subst out
    change ScanStates numbering depth parent owner child level n s remaining at trace
    cases trace with
    | stop fit => exact fit
    | visit fit _ _ => exact fit
  | cons v rest ih =>
    change ScanStates numbering depth parent owner child level n s (v :: (rest ++ remaining)) at trace
    cases trace with
    | @visit _ _ _ next units _ offered later =>
      cases head : scanIndexed numbering depth parent owner child level next rest with
      | none => simp [scanIndexed,offered,head] at ran
      | some scan =>
        have shape : (⟨scan.queues,scan.inspected+1,units+scan.units+8⟩ : MeteredRow α) = out := by
          simpa [scanIndexed,offered,head] using ran
        rw [←shape]
        exact ih next later scan head

end DynamicLexBFS.OrdinaryBFSInsertionScanSpace
