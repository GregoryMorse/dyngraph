module
public import PaperWholeSpaceOuterSplice

@[expose] public section

/-! Use the existing front reads, member edits, and empty-cell tests.
The detached slot is released at the point where its live links are removed. -/
namespace DynamicLexBFS.PaperWholeSpaceOuterCallers
open PaperRequestProgram PaperRequestBind

def finishPop (width bits cell vertex : Nat) (empty : Bool) : Program width (Option Nat) :=
  if empty then
    bind (PaperWholeSpaceListRelease.retire width bits 0 (some 0) cell)
      (fun _ => .halt (some vertex) 0)
  else .halt (some vertex) 0

def popTail (width bits : Nat) : Option (Nat × Nat) → Program width (Option Nat)
  | none => .halt none 0
  | some (cell, vertex) =>
    bind (PaperMemberWordProgram.program width bits .erase vertex 0) (fun _ =>
      bind (PaperMemberWordEmpty.program width bits cell) (finishPop width bits cell vertex))

def pop (width bits : Nat) : Program width (Option Nat) :=
  charge 64 (bind (PaperFrontWordRead.peek width bits) (popTail width bits))

def split (width bits source fresh : Nat) (hits : List Nat) : Program width Unit :=
  charge 64 (bind (PaperMemberWordLoops.batch width bits false fresh hits) (fun _ =>
    bind (PaperMemberWordEmpty.program width bits source)
      (PaperWholeSpaceOuterSplice.program width bits source fresh)))

def dropped (state : IndexedRefinement.State Nat) : Option Nat :=
  match (PaperRecordingFront.peek state).value with
  | none => none
  | some (cell, vertex) =>
    if (PaperRecordingCells.emptyCell (PaperRecordingCells.erase state.members vertex).value cell).value then
      some cell
    else none

def splitDrops (state : IndexedRefinement.State Nat) (source fresh : Nat) (hits : List Nat) : Bool :=
  (PaperRecordingCells.emptyCell (PaperRecordingCells.transfer fresh hits state.members).value source).value

def releasedState (state : IndexedRefinement.State Nat) (slot : Option Nat) : IndexedRefinement.State Nat :=
  match slot with
  | none => state
  | some cell => ⟨state.members, PaperWholeSpaceListRelease.clearFields state.outer (some 0) cell⟩

end DynamicLexBFS.PaperWholeSpaceOuterCallers
