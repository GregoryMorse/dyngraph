module

public import LNF.Reducible.SourceDfsOrderedTreeRuns

public section

/-! Literal native-integer readonly locateNextTrigger selection. Nested
    max/min/default/filter/tuple order and repeated CURRENT reads are explicit.
    This models the frozen selector; it does not assert its refuted D2 claim. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def deletionDecodeInts : List Value → Option (List Int)
  | [] => some []
  | .integer value :: rest => do
    let tail ← deletionDecodeInts rest
    return value :: tail
  | _ => none

@[expose] def deletionArrayInts (heap : Heap) (receiver : Value) : Option (List Int) :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.array values) => deletionDecodeInts values
    | _ => none
  | _ => none

@[expose] def deletionSetInts (heap : Heap) (receiver : Value) : Option (List Int) :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.set values) => deletionDecodeInts values
    | _ => none
  | _ => none

@[expose] def deletionSlotInt (heap : Heap) (intervals : Nat) (node : Int) (index : Nat) : Option Int := do
  let .integer value ← intervalSlotRead heap (.reference intervals) node index | none
  return value

@[expose] def deletionRootInt (heap : Heap) (tree : Nat) : Option Int := do
  let .integer root ← readAttribute heap (.reference tree) "virtual_root" | none
  return root

@[expose] def deletionParentChildren (heap : Heap) (tree : Nat) (parent : Int) : Option (List Int) := do
  let root ← deletionRootInt heap tree
  let receiver ← if parent != root then do
    let successors ← readAttribute heap (.reference tree) "succ"
    readSubscript heap successors (.integer parent)
  else readAttribute heap (.reference tree) "root_succ"
  deletionArrayInts heap receiver

@[expose] def deletionEligiblePosts (heap : Heap) (intervals : Nat) (target : Int) (trigger : Option Int) : List Int → Option (List Int)
  | [] => some []
  | child :: rest => do
    let pre ← deletionSlotInt heap intervals child 0
    let boundary ← deletionSlotInt heap intervals (trigger.getD target) 0
    if pre ≤ boundary then
      let post ← deletionSlotInt heap intervals child 1
      let tail ← deletionEligiblePosts heap intervals target trigger rest
      return post :: tail
    else deletionEligiblePosts heap intervals target trigger rest

@[expose] def deletionMaxOr (fallback : Int) : List Int → Int
  | [] => fallback
  | first :: rest => rest.foldl max first

@[expose] def deletionLocalEarliest (heap : Heap) (tree intervals : Nat) (target : Int) (trigger : Option Int) (parent : Int) : Option Int := do
  let firstPre ← deletionSlotInt heap intervals parent 0
  let children ← deletionParentChildren heap tree parent
  let defaultPre ← deletionSlotInt heap intervals parent 0
  let posts ← deletionEligiblePosts heap intervals target trigger children
  return max (firstPre + 1) (deletionMaxOr defaultPre posts + 1)

@[expose] def deletionParentScores (heap : Heap) (tree intervals vc : Nat) (target : Int) (trigger : Option Int) :
    List Int → Option (List (Int × Int))
  | [] => some []
  | parent :: rest => do
    let member ← nativeIntSetContains heap (.reference vc) parent
    if member then deletionParentScores heap tree intervals vc target trigger rest
    else
      let earliest ← deletionLocalEarliest heap tree intervals target trigger parent
      let tail ← deletionParentScores heap tree intervals vc target trigger rest
      return (earliest, parent) :: tail

@[expose] def deletionMinimum {A : Type} (before : A → A → Bool) : List A → Option A
  | [] => none
  | first :: rest => some (rest.foldl (fun chosen candidate => if before candidate chosen then candidate else chosen) first)

@[expose] def deletionPairLE (first second : Int × Int) : Bool :=
  decide (first.1 < second.1 ∨ first.1 = second.1 ∧ first.2 ≤ second.2)

@[expose] def deletionEarliestParent (heap : Heap) (tree intervals pred vc : Nat) (target : Int) (trigger : Option Int) (node : Int) :
    Option (Option (Int × Int)) := do
  let root ← deletionRootInt heap tree
  let predecessors ← readSubscript heap (.reference pred) (.integer node)
  let parents ← deletionSetInts heap predecessors
  let scores ← deletionParentScores heap tree intervals vc target trigger (root :: parents)
  return deletionMinimum deletionPairLE scores

structure DeletionSelectorCandidate where
  earliest : Int
  parent : Int
  originalPre : Int
  trigger : Int

@[expose] def deletionCandidateLE (first second : DeletionSelectorCandidate) : Bool :=
  decide (first.earliest < second.earliest ∨ first.earliest = second.earliest ∧
    (first.parent < second.parent ∨ first.parent = second.parent ∧
      (first.originalPre < second.originalPre ∨ first.originalPre = second.originalPre ∧ first.trigger ≤ second.trigger)))

@[expose] def deletionCandidateRows (heap : Heap) (tree intervals pred vc : Nat) (target : Int) (trigger : Option Int) :
    List Int → Option (List DeletionSelectorCandidate)
  | [] => some []
  | node :: rest => do
    let parent ← deletionEarliestParent heap tree intervals pred vc target trigger node
    -- The generator builds ALL tuple fields before the outer None filter.
    let pre ← deletionSlotInt heap intervals node 0
    let tail ← deletionCandidateRows heap tree intervals pred vc target trigger rest
    match parent with
    | none => return tail
    | some (earliest, parent) => return ⟨earliest, parent, pre, node⟩ :: tail

@[expose] def deletionLocateCandidate (heap : Heap) (tree intervals pred vc : Nat) (target : Int) (trigger : Option Int) :
    Option DeletionSelectorCandidate := do
  let candidates ← deletionSetInts heap (.reference vc)
  let rows ← deletionCandidateRows heap tree intervals pred vc target trigger candidates
  deletionMinimum deletionCandidateLE rows

theorem deletionMinimum_empty {A : Type} (order : A → A → Bool) : deletionMinimum order [] = none := rfl

theorem deletionLocateCandidate_empty {heap : Heap} {tree intervals pred vc : Nat} {target : Int} {trigger : Option Int}
    (empty : heap vc = some (.set [])) : deletionLocateCandidate heap tree intervals pred vc target trigger = none := by
  simp [deletionLocateCandidate, deletionSetInts, empty, deletionDecodeInts, deletionCandidateRows, deletionMinimum]

end LNF.Reducible.DfsD3
