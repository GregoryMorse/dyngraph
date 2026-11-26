module
public import OrdinaryBFSInsertionCardinality
public import OrdinaryBFSInsertionQueues

@[expose] public section

set_option autoImplicit false

/-! BFS:25 and BFS:revised:level_access. Executable one-based boundaries,
the level-end array write, and the three outcomes of the outer test. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionBounds
open OrdinaryBFSNumberingSweep
variable {α : Type}

inductive Decision where
  | keepGoing
  | full
  | empty
  deriving DecidableEq

def decideExit (newNode pending : Bool) (last indexSize readSize previousEnd : Nat) : Decision :=
  if pending = true ∨ (newNode = true ∧ last ≠ indexSize) then .keepGoing
  else if last = readSize then .full
  else if last = previousEnd then .empty
  else .keepGoing

def writeEnd (ends : Array Nat) (newNode : Bool) (depth last : Nat) : Array Nat :=
  if depth < ends.size then ends.setIfInBounds depth last
  else if newNode = true ∧ ends.size-1 ≤ depth then ends.push last
  else ends

def trim (ends : Array Nat) (depth : Nat) : Decision → Array Nat
  | .keepGoing => ends
  | .full => ends.extract 0 (depth+1)
  | .empty => ends.extract 0 depth

theorem trim_sizes (ends : Array Nat) (depth : Nat) :
    (trim ends depth .full).size = min (depth+1) ends.size ∧
    (trim ends depth .empty).size = min depth ends.size := by
  simp [trim,Array.size_extract]

theorem trim_reads (ends : Array Nat) (depth k : Nat) :
    (trim ends depth .full)[k]? = (if k < min (depth+1) ends.size then ends[k]? else none) ∧
    (trim ends depth .empty)[k]? = (if k < min depth ends.size then ends[k]? else none) := by
  simp [trim,Array.getElem?_extract]

structure LevelExit where
  first : Nat
  last : Nat
  depth : Nat
  action : Decision
  ends : Array Nat

def finishLevel (ends : Array Nat) (newNode pending : Bool) (ownerDepth : Nat)
    (s t : Numbering α) : Option LevelExit := do
  let depth := ownerDepth+1
  let last := t.next-1
  let updated := writeEnd ends newNode depth last
  let prior ← updated[ownerDepth]?
  let action := decideExit newNode pending last t.indexSize t.readSize prior
  return ⟨s.next,last,depth,action,trim updated depth action⟩

theorem write_keeps_earlier (ends : Array Nat) (newNode : Bool) (depth last k : Nat)
    (earlier : k < depth) (existsBefore : k < ends.size) :
    (writeEnd ends newNode depth last)[k]? = ends[k]? := by
  unfold writeEnd
  split
  · exact Array.getElem?_setIfInBounds_ne (by omega)
  · split
    · rw [Array.getElem?_push,ite_eq_right (Nat.ne_of_lt existsBefore)]
    · rfl

theorem write_current (ends : Array Nat) (newNode : Bool) (d last : Nat)
    (previous : d < ends.size) (appendAllowed : d+1 < ends.size ∨ newNode = true) :
    (writeEnd ends newNode (d+1) last)[d+1]? = some last := by
  by_cases allocated : d+1 < ends.size
  · simpa only [writeEnd,ite_eq_left allocated] using
      Array.getElem?_setIfInBounds_self_of_lt (a := last) allocated
  · have new := appendAllowed.resolve_left allocated
    have atEnd : d+1 = ends.size := by omega
    have append : newNode = true ∧ ends.size-1 ≤ d+1 := ⟨new,by omega⟩
    rw [writeEnd,ite_eq_right allocated,ite_eq_left append,Array.getElem?_push,ite_eq_left atEnd]

theorem write_size_mono (ends : Array Nat) (newNode : Bool) (depth last : Nat) :
    ends.size ≤ (writeEnd ends newNode depth last).size := by
  unfold writeEnd
  split
  · simp
  · split <;> simp

theorem finish_with_lengths (s t : Numbering α) (previousEnd last : Nat)
    (before : s.next = previousEnd+1) (after : t.next = last+1)
    (ends : Array Nat) (newNode pending : Bool) (ownerDepth : Nat)
    (previous : ends[ownerDepth]? = some previousEnd) :
    finishLevel ends newNode pending ownerDepth s t =
      let action := decideExit newNode pending last t.indexSize t.readSize previousEnd
      some ⟨previousEnd+1,last,ownerDepth+1,action,
        trim (writeEnd ends newNode (ownerDepth+1) last) (ownerDepth+1) action⟩ := by
  have existsBefore : ownerDepth < ends.size := (Array.getElem?_eq_some_iff.mp previous).1
  unfold finishLevel
  simp only [before,after,Nat.add_sub_cancel]
  rw [write_keeps_earlier ends newNode _ _ _ (by omega) existsBefore,previous]
  rfl

theorem finish_on_prefix (base s t : Numbering α) (done written : List α)
    (before : Prefix base s done) (after : Prefix base t (done ++ written))
    (ends : Array Nat) (newNode pending : Bool) (ownerDepth : Nat)
    (previous : ends[ownerDepth]? = some done.length) :
    finishLevel ends newNode pending ownerDepth s t =
      let last := (done ++ written).length
      let action := decideExit newNode pending last t.indexSize t.readSize done.length
      some ⟨done.length+1,last,ownerDepth+1,action,
        trim (writeEnd ends newNode (ownerDepth+1) last) (ownerDepth+1) action⟩ :=
  finish_with_lengths s t done.length (done ++ written).length before.next after.next ends newNode pending ownerDepth previous

theorem next_count (done written : List α) :
    (done ++ written).length + 1 - (done.length+1) = written.length := by
  simp only [List.length_append]
  omega

end DynamicLexBFS.OrdinaryBFSInsertionBounds
