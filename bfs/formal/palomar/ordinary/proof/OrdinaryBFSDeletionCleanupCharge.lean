module
public import OrdinaryBFSDeletionCleanupRun
public import OrdinaryBFSTreeUnits

@[expose] public section

set_option autoImplicit false

/-! BFS:revised:accounting. Charge the real reverse-log traversal using
unit dictionary requests and indexed operations. Each visited log cell
pays for its flag lookup and branch. A dead leaf pays the proved tree
and counter charges and a fixed charge for its two numbering edits. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionCleanupCharge
open OrdinaryBFSState OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionRepairState
open OrdinaryBFSDeletionCleanupNumbers OrdinaryBFSDeletionCleanupRun OrdinaryBFSRowCounts
open OrdinaryBFSTreeUnits
variable {α : Type} [DecidableEq α]

def eraseCounted (r : α) (s : Body α) (v : α) : Body α × Nat :=
  let step := VirtualCleanupStep.erase r s.tree v
  let previous := VirtualTree.parent r s.tree v
  let result := {s with
    tree := step.1
    sizes := moveCounts s.sizes previous none
    numbering := popNumber s.numbering v}
  (result,step.2 + sizeChangeUnits previous none + 6)

def cleanupCounted (r : α) : List α → Body α → Body α × Nat
  | [], s => (s,0)
  | v::rest, s =>
    if s.unreachable v then
      let step := eraseCounted r s v
      let tail := cleanupCounted r rest step.1
      (tail.1,step.2+tail.2+2)
    else
      let tail := cleanupCounted r rest s
      (tail.1,tail.2+2)

theorem cleanup_projection (r : α) (log : List α) (s : Body α) :
    (cleanupCounted r log s).1 = cleanup r log s := by
  induction log generalizing s with
  | nil => rfl
  | cons v rest ih =>
    cases flag : s.unreachable v with
    | false => simpa [cleanupCounted,cleanup,flag] using ih s
    | true => simpa [cleanupCounted,cleanup,flag,show (eraseCounted r s v).1 = erase r s v from rfl]
        using ih (erase r s v)

theorem cleanup_charge (r : α) (log : List α) (s : Body α) :
    (cleanupCounted r log s).2 ≤ 47 * log.length := by
  induction log generalizing s with
  | nil => simp [cleanupCounted]
  | cons v rest ih =>
    cases flag : s.unreachable v with
    | false =>
      have later := ih s
      simp only [cleanupCounted,flag,Bool.false_eq_true,ite_false,List.length_cons]
      omega
    | true =>
      have later := ih (erase r s v)
      have tree := cleanup_tree_units r v s.tree
      have counter := size_charge (VirtualTree.parent r s.tree v) none
      simp only [cleanupCounted,flag,ite_true,List.length_cons,
        show (eraseCounted r s v).1 = erase r s v from rfl]
      change (VirtualCleanupStep.erase r s.tree v).2 + sizeChangeUnits (VirtualTree.parent r s.tree v) none + 6 +
          (cleanupCounted r rest (erase r s v)).2 + 2 ≤ 47*(rest.length+1)
      omega

end DynamicLexBFS.OrdinaryBFSDeletionCleanupCharge
