module
public import PaperMemberWordLinks

@[expose] public section

namespace DynamicLexBFS.PaperMemberWordProgram
open PaperRequestProgram PaperRequestBind PaperMemberWordModel PaperMemberWordLinks PaperVerifierMeter
open PaperIndexedWordTransport

inductive Op where | move | erase | insert | prepend

def edited (width bits : Nat) (op : PaperIndexedWordCost.Op) (a b v : Nat) (value : Option Nat) : Program width Unit :=
  bind (linksProgram width bits op a b) (fun _ => writeOwner width bits v value)
def editSource (op : PaperIndexedWordCost.Op) (state : IndexedCells.State Nat) (a b : IndexedCells.Address Nat)
    (v : Nat) (value : Option Nat) : Result (IndexedCells.State Nat) :=
  let first := linksSource op state a b
  ⟨owned first.value v value,first.words,first.requests+1⟩

def branch (width bits : Nat) (op : Op) (v target : Nat) (found : Option Nat) : Program width Unit :=
  match op,found with
  | .move,none => .halt () 0
  | .move,some old => if old=target then .halt () 0 else
      edited width bits .move (vertexCode v) (cellCode target) v (some target)
  | .erase,none => .halt () 0
  | .erase,some _ => edited width bits .unlink (vertexCode v) (vertexCode v) v none
  | .insert,some _ => .halt () 0
  | .insert,none => edited width bits .insert (cellCode target) (vertexCode v) v (some target)
  | .prepend,some _ => .halt () 0
  | .prepend,none => bind (readNext width bits (cellCode target))
      (fun pivot => edited width bits .insert pivot (vertexCode v) v (some target))

def program (width bits : Nat) (op : Op) (v target : Nat) : Program width Unit :=
  charge 64 (bind (readOwner width bits v) (branch width bits op v target))

def source (op : Op) (state : IndexedCells.State Nat) (v target : Nat) : Result (IndexedCells.State Nat) :=
  match op with
  | .move => PaperRecordingCells.move state v target
  | .erase => PaperRecordingCells.erase state v
  | .insert => PaperRecordingCells.insert state v target
  | .prepend => PaperRecordingCells.prepend state v target

def branchSource (op : Op) (state : IndexedCells.State Nat) (v target : Nat) : Result (IndexedCells.State Nat) :=
  match op,state.owner v with
  | .move,none => ⟨state,0,0⟩
  | .move,some old => if old=target then ⟨state,0,0⟩ else
      editSource .move state (IndexedCells.member v) (IndexedCells.sentinel target) v (some target)
  | .erase,none => ⟨state,0,0⟩
  | .erase,some _ => editSource .unlink state (IndexedCells.member v) (IndexedCells.member v) v none
  | .insert,some _ => ⟨state,0,0⟩
  | .insert,none => editSource .insert state (IndexedCells.sentinel target) (IndexedCells.member v) v (some target)
  | .prepend,some _ => ⟨state,0,0⟩
  | .prepend,none =>
      let out := editSource .insert state (state.links.next (IndexedCells.sentinel target)) (IndexedCells.member v) v (some target)
      ⟨out.value,out.words,out.requests+1⟩

theorem source_guard (op : Op) (state : IndexedCells.State Nat) (v target : Nat) :
    source op state v target=
      let out := branchSource op state v target
      ⟨out.value,out.words+64,out.requests+1⟩ := by
  cases op with
  | move =>
    cases ho : state.owner v with
    | none => simp only [source,branchSource,PaperRecordingCells.move,ho]
    | some old =>
      by_cases he : old=target
      · simp only [source,branchSource,PaperRecordingCells.move,ho,ite_eq_left he]
      · simp only [source,branchSource,PaperRecordingCells.move,ho,ite_eq_right he,
          editSource,linksSource,PaperIndexedWordCost.source,owned,linked]
  | erase =>
    cases ho : state.owner v with
    | none => simp only [source,branchSource,PaperRecordingCells.erase,ho]
    | some old => simp only [source,branchSource,PaperRecordingCells.erase,ho,editSource,linksSource,
        PaperIndexedWordCost.source,owned,linked,PaperRecordingLinks.unlink]
  | insert =>
    cases ho : state.owner v with
    | some old => simp only [source,branchSource,PaperRecordingCells.insert,ho]
    | none => simp only [source,branchSource,PaperRecordingCells.insert,ho,editSource,linksSource,
        PaperIndexedWordCost.source,owned,linked,PaperRecordingLinks.insertBefore]
  | prepend =>
    cases ho : state.owner v with
    | some old => simp only [source,branchSource,PaperRecordingCells.prepend,ho]
    | none => simp only [source,branchSource,PaperRecordingCells.prepend,ho,editSource,linksSource,
        PaperIndexedWordCost.source,owned,linked,PaperRecordingLinks.insertBefore]

theorem source_bounds (op : Op) (state : IndexedCells.State Nat) (v target : Nat) :
    (source op state v target).words≤256 ∧ (source op state v target).requests≤11 := by
  cases op with
  | move =>
    cases ho : state.owner v with
    | none => simp only [source,PaperRecordingCells.move,ho];change 64≤256 ∧ 1≤11;decide
    | some old =>
      by_cases he : old=target
      · simp only [source,PaperRecordingCells.move,ho,ite_eq_left he];change 64≤256 ∧ 1≤11;decide
      · simp only [source,PaperRecordingCells.move,ho,ite_eq_right he];change 256≤256 ∧ 11≤11;decide
  | erase =>
    cases ho : state.owner v with
    | none => simp only [source,PaperRecordingCells.erase,ho];change 64≤256 ∧ 1≤11;decide
    | some old => simp only [source,PaperRecordingCells.erase,ho];change 128≤256 ∧ 6≤11;decide
  | insert =>
    cases ho : state.owner v with
    | some old => simp only [source,PaperRecordingCells.insert,ho];change 64≤256 ∧ 1≤11;decide
    | none => simp only [source,PaperRecordingCells.insert,ho];change 128≤256 ∧ 7≤11;decide
  | prepend =>
    cases ho : state.owner v with
    | some old => simp only [source,PaperRecordingCells.prepend,ho];change 64≤256 ∧ 1≤11;decide
    | none => simp only [source,PaperRecordingCells.prepend,ho];change 128≤256 ∧ 8≤11;decide

end DynamicLexBFS.PaperMemberWordProgram
