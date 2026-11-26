module
public import PaperWholeSpacePrepareCore

@[expose] public section

/-! D4 / LEX:complexity:certificate_space, lem:correction, extra:reclamation.
Cumulative temporary arena reservations for the SAME boundary procedures.
A recursive/local block has 128 words: scalar/handle locals, result tags and
at most one copied row/member cons. Fixed surgery uses four such blocks for
its own locals and bounded row/fork wrappers. All member payloads are borrowed
unless a list cons is actually executed. Field/map operations reuse the
accepted mutable ADTs; persistent records and dictionary migration are separate.
Retaining all these blocks until phase exit overcounts every local lifetime.
These observations are ghost counts, not a second execution of the algorithm. -/
namespace DynamicLexBFS.PaperWholeSpaceBoundary
open History CertificateHeap PaperWholeSpacePrepare

def memberAlloc (y : Nat) : List Nat → Nat
  | [] => 128
  | v::rest => if v=y then 128 else 128+memberAlloc y rest

def seekAlloc (y : Nat) : Rows → Nat
  | [] => 128
  | row::rest => if (BoundaryRows.member y row.2).1 then 128+memberAlloc y row.2
    else 128+memberAlloc y row.2+seekAlloc y rest

def getAlloc (slot : Nat) : Rows → Nat
  | [] => 128
  | (c,_)::rest => if slot=c then 128 else 128+getAlloc slot rest

def eraseAlloc (y : Nat) : List Nat → Nat
  | [] => 128
  | v::rest => if v=y then 128 else 128+eraseAlloc y rest

def appendAlloc {α : Type} : List α → Nat
  | [] => 128
  | _::rest => 128+appendAlloc rest

def editAlloc (ins : Bool) (y : Nat) : MemberLists.CellEvent Nat → Nat
  | .unsplit C => if ins then 128+eraseAlloc y C else 128
  | .split H M => if ins then 128+eraseAlloc y M else
      if (BoundaryLists.erase y H).1=[] then 128+eraseAlloc y H+appendAlloc H
      else 128+eraseAlloc y H

def dropAlloc (slots : List Nat) : Rows → Nat
  | [] => 128
  | row::rest => 128+memberAlloc row.1 slots+dropAlloc slots rest

def replaceAlloc (slots : List Nat) (fresh : Rows) : Rows → Nat
  | [] => 128
  | row::rest => if (BoundaryRows.member row.1 slots).1 then
      128+memberAlloc row.1 slots+dropAlloc slots rest+appendAlloc fresh
    else 128+memberAlloc row.1 slots+replaceAlloc slots fresh rest

def readAlloc (state : CollapseView.State Nat) (rows : Rows) (handle : Nat) : Nat :=
  match state.stores.heap handle with
  | none => 128
  | some node => match node.data with
    | .done _ _ => 128
    | .cell c => 128+getAlloc c rows
    | .branch _ _ left right =>
      match state.stores.heap left,state.stores.heap right with
      | some ⟨_,_,.cell c⟩,some ⟨_,_,.cell d⟩ => 128+getAlloc c rows+getAlloc d rows
      | _,_ => 128

def locateAlloc (state : CollapseView.State Nat) (rows : Rows) (pivot y time : Nat) : Nat :=
  match (BoundaryRows.seek y rows).1 with
  | none => 128+seekAlloc y rows
  | some row => match (BoundaryLocate.target state pivot time row.1).1 with
    | none => 256+seekAlloc y rows
    | some handle => 256+seekAlloc y rows+readAlloc state rows handle

def clearAlloc : Nat → Nat → CertificateReclaim.Stores Nat → Nat
  | 0,_,_ => 128
  | fuel+1,i,state => match state.heap i with
    | none => 128
    | some node => match node.data with
      | .cell _ | .done _ _ => 128
      | .branch _ _ left right =>
        128+clearAlloc fuel left state+clearAlloc fuel right (CertificateReclaim.clear fuel left state).1

def collapseAlloc (state : CollapseView.State Nat) (target : Nat) : Nat :=
  match state.stores.heap target with
  | none => 128
  | some _ => 128+clearAlloc state.nextNode target state.stores

def surgeryAlloc (state : CollapseView.State Nat) (target : Nat) (ins : Bool) (y : Nat)
    (event : MemberLists.CellEvent Nat) : Nat :=
  512+editAlloc ins y event+collapseAlloc state target

def assembleAlloc (state : CollapseView.State Nat) (rows : Rows) (ins : Bool) (pivot y time : Nat) : Nat :=
  match (BoundaryLocate.locate state rows pivot y time).1 with
  | none => 128+locateAlloc state rows pivot y time
  | some (handle,event) =>
    256+locateAlloc state rows pivot y time+surgeryAlloc state handle ins y event+
      replaceAlloc (BoundarySlots.read state handle).1 (BoundaryLocal.surgery state handle ins pivot y time event).rows rows

def insertAlloc (target : Nat) : List Nat → IndexedCells.State Nat → Nat
  | [],_ => 128
  | v::rest,state => 128+insertAlloc target rest (IndexedCells.insert state v target).1

def seedAlloc : Rows → IndexedRefinement.State Nat → Nat
  | [],_ => 128
  | (slot,C)::rest,state =>
    128+insertAlloc slot C state.members+seedAlloc rest (IndexedSeed.appendCell state slot C).1

def rebuildAlloc (state : CollapseView.State Nat) (partition : IndexedRefinement.State Nat) (rows : Rows)
    (ins : Bool) (pivot y time : Nat) : Nat :=
  let assembled:=BoundaryAssemble.assemble state rows ins pivot y time
  128+assembleAlloc state rows ins pivot y time+seedAlloc assembled.rows partition

/-- A phase-local arena retains all reservations until its explicit exit.
The actual fixed-word blocks can be reused after that exit. -/
structure Arena where
  words : Nat

def reserve (state : Arena) (words : Nat) : Arena := ⟨state.words+words⟩

def exitArena : Arena := ⟨0⟩

end DynamicLexBFS.PaperWholeSpaceBoundary
