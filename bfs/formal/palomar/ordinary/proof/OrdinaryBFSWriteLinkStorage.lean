module
public import OrdinaryBFSMixedChildren
public import OrdinaryBFSVirtualTreeStorage

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Chain the sparse link invariant along
the trace of the actual numbered writes. Quiet blocks change no links.
Each scan records the exact edit of its tree before the adjacency scan. -/
namespace DynamicLexBFS.OrdinaryBFSWriteLinkStorage
open OrdinaryBFSLayerTrace OrdinaryBFSMixedChildren OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSNumberingSweep OrdinaryBFSParentBody
variable {α : Type} [DecidableEq α]

theorem scanned_supported (succ : α → List α) (r owner v : α) (lvl : Nat) (base : Numbering α)
    (done : List α) (before after : State α)
    (emitted : ScannedChild succ r owner v lvl base done before after)
    (supported : TreeSupport r before.tree) : TreeSupport r after.tree := by
  rw [emitted.editedTree]
  have away : v ≠ r := fun same => emitted.fresh (same.symm ▸ emitted.ready.rootWritten)
  exact child_edit_supported r before.tree owner v lvl _ _ emitted.ready.tree away supported

theorem writes_supported (succ : α → List α) (r : α) (lvl : Nat) (base : Numbering α)
    (done row scanned : List α) (before after : State α)
    (executed : Writes succ r lvl base done row scanned before after) (supported : TreeSupport r before.tree) :
    TreeSupport r after.tree := by
  induction executed with
  | empty => exact supported
  | quiet same _ _ _ ih =>
    apply ih
    rw [same]
    exact supported
  | scan emitted _ ih => exact ih (scanned_supported succ r _ _ lvl base _ _ _ emitted supported)

theorem trace_supported (succ : α → List α) (r owner : α) (lvl : Nat) (base : Numbering α)
    (done row : List α) (before after : State α) (executed : Trace succ r owner lvl base done row before after)
    (supported : TreeSupport r before.tree) : TreeSupport r after.tree :=
  writes_supported succ r lvl base done row row before after
    (writes_of_scans succ r owner lvl base done row before after executed) supported

end DynamicLexBFS.OrdinaryBFSWriteLinkStorage
