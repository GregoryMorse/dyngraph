module
public import OrdinaryBFSInsertionBounds
public import OrdinaryBFSBoundaryEdits

@[expose] public section

set_option autoImplicit false

/-! BFS:25, BFS:revised:level_access and BFS:revised:accounting. Write or
append the current endpoint in the stored array. Use the same exit test
as the insertion correctness proof and pop obsolete tail cells one at a
time. The fixed 24 units cover the rank and boundary reads, the branch
tests, and scalar arithmetic and control. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedLevelExit
open OrdinaryBFSInsertionBounds OrdinaryBFSBoundaryEdits OrdinaryBFSNumberingSweep
variable {α : Type}

def writeIndexed (ends : Array Nat) (newNode : Bool) (depth last : Nat) : Array Nat × Nat :=
  if depth < ends.size then (ends.setIfInBounds depth last,1)
  else if newNode = true ∧ ends.size-1 ≤ depth then (ends.push last,1)
  else (ends,0)

theorem write_refines (ends : Array Nat) (newNode : Bool) (depth last : Nat) :
    (writeIndexed ends newNode depth last).1 = writeEnd ends newNode depth last ∧
      (writeIndexed ends newNode depth last).2 ≤ 1 := by
  by_cases replace : depth < ends.size
  · simp only [writeIndexed,writeEnd,ite_eq_left replace]
    exact ⟨True.intro,Nat.le_refl _⟩
  · by_cases append : newNode = true ∧ ends.size-1 ≤ depth
    · simp only [writeIndexed,writeEnd,ite_eq_right replace,ite_eq_left append]
      exact ⟨True.intro,Nat.le_refl _⟩
    · simp only [writeIndexed,writeEnd,ite_eq_right replace,ite_eq_right append]
      exact ⟨True.intro,Nat.zero_le _⟩

def trimIndexed (ends : Array Nat) (depth : Nat) : Decision → Array Nat × Nat
  | .keepGoing => (ends,0)
  | .full => trimTail ends (depth+1)
  | .empty => trimTail ends depth

theorem trim_refines (ends : Array Nat) (depth : Nat) (action : Decision) :
    (trimIndexed ends depth action).1 = trim ends depth action ∧
      (trimIndexed ends depth action).2 = ends.size-(trim ends depth action).size := by
  cases action with
  | keepGoing => simp [trimIndexed,trim]
  | full =>
    obtain ⟨data,count⟩ := trim_tail ends (depth+1)
    refine ⟨data,?_⟩
    change (trimTail ends (depth+1)).2 = ends.size-(trim ends depth .full).size
    rw [count,(trim_sizes ends depth).1]
    omega
  | empty =>
    obtain ⟨data,count⟩ := trim_tail ends depth
    refine ⟨data,?_⟩
    change (trimTail ends depth).2 = ends.size-(trim ends depth .empty).size
    rw [count,(trim_sizes ends depth).2]
    omega

structure ExitWork where
  exit : LevelExit
  edits : Nat
  units : Nat

def finishIndexed (ends : Array Nat) (newNode pending : Bool) (ownerDepth : Nat)
    (s t : Numbering α) : Option ExitWork := do
  let depth := ownerDepth+1
  let last := t.next-1
  let updated := writeIndexed ends newNode depth last
  let prior ← updated.1[ownerDepth]?
  let action := decideExit newNode pending last t.indexSize t.readSize prior
  let cut := trimIndexed updated.1 depth action
  let edits := updated.2+cut.2
  return ⟨⟨s.next,last,depth,action,cut.1⟩,edits,24+edits⟩

theorem finish_refines (ends : Array Nat) (newNode pending : Bool) (ownerDepth : Nat)
    (s t : Numbering α) (old : LevelExit) (executed : finishLevel ends newNode pending ownerDepth s t = some old) :
    ∃ checked, finishIndexed ends newNode pending ownerDepth s t = some checked ∧
      checked.exit = old ∧ checked.units = 24+checked.edits ∧
      checked.edits ≤ 1+((writeEnd ends newNode (ownerDepth+1) (t.next-1)).size-old.ends.size) := by
  let depth := ownerDepth+1
  let last := t.next-1
  let updated := writeEnd ends newNode depth last
  let written := writeIndexed ends newNode depth last
  have ⟨data,writeUnits⟩ : written.1 = updated ∧ written.2 ≤ 1 := write_refines ends newNode depth last
  cases prior : updated[ownerDepth]? with
  | none =>
    have read : (writeEnd ends newNode (ownerDepth+1) (t.next-1))[ownerDepth]? = none := prior
    simp [finishLevel,read] at executed
  | some before =>
    let action := decideExit newNode pending last t.indexSize t.readSize before
    let cut := trimIndexed updated depth action
    have read : (writeEnd ends newNode (ownerDepth+1) (t.next-1))[ownerDepth]? = some before := prior
    have shape : (⟨s.next,last,depth,action,trim updated depth action⟩ : LevelExit) = old := by
      simpa [finishLevel,read,updated,depth,last,action] using executed
    subst old
    have ⟨values,pops⟩ : cut.1 = trim updated depth action ∧
        cut.2 = updated.size-(trim updated depth action).size := trim_refines updated depth action
    let edits := written.2+cut.2
    refine ⟨⟨⟨s.next,last,depth,action,cut.1⟩,edits,24+edits⟩,?_,?_,rfl,?_⟩
    · unfold finishIndexed
      change (written.1[ownerDepth]? >>= _) = _
      have contents : written.1 = updated := data
      rw [contents,prior]
      rfl
    · rw [values]
    · change written.2+cut.2 ≤ 1+(updated.size-(trim updated depth action).size)
      have atMost : written.2 ≤ 1 := writeUnits
      rw [pops]
      omega

end DynamicLexBFS.OrdinaryBFSIndexedLevelExit
