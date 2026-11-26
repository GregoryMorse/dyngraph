module
public import PaperFrontWordRead

@[expose] public section

namespace DynamicLexBFS.PaperFrontWordFocus
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperVerifierMeter
open PaperOuterWordModel PaperCellWordRange PaperFrontWordModel

def branch (width bits v cell front : Nat) : Program width (Option Nat) :=
  if cell=front ∧ cell≠0 then
    bind (PaperMemberWordProgram.program width bits .erase v 0) (fun _ =>
      bind (PaperMemberWordProgram.program width bits .prepend v cell) (fun _ => .halt (some cell) 0))
  else .halt none 0

def afterOwner (width bits v : Nat) : Option Nat → Program width (Option Nat)
  | none => .halt none 0
  | some cell => bind (PaperFrontWordRead.front width bits) (branch width bits v cell)

def program (width bits v : Nat) :=
  charge 64 (bind (PaperMemberWordModel.readOwner width bits v) (afterOwner width bits v))

def branchSource (state : IndexedRefinement.State Nat) (v cell front : Nat) : Result (Option Nat × IndexedRefinement.State Nat) :=
  if cell=front ∧ cell≠0 then
    let erased := PaperRecordingCells.erase state.members v
    let filled := PaperRecordingCells.prepend erased.value v cell
    ⟨(some cell,⟨filled.value,state.outer⟩),erased.words+filled.words,erased.requests+filled.requests⟩
  else ⟨(none,state),0,0⟩

def ownerSource (state : IndexedRefinement.State Nat) (v : Nat) : Result (Option Nat × IndexedRefinement.State Nat) :=
  match state.members.owner v with
  | none => ⟨(none,state),0,0⟩
  | some cell =>
    let out := branchSource state v cell (state.outer.next 0)
    ⟨out.value,out.words,out.requests+1⟩

theorem source_guard (state : IndexedRefinement.State Nat) (v : Nat) :
    PaperRecordingFront.focus state v=
      let out := ownerSource state v
      ⟨out.value,out.words+64,out.requests+1⟩ := by
  cases ho : state.members.owner v with
  | none => simp only [PaperRecordingFront.focus,ownerSource,ho]
  | some cell =>
    by_cases ht : cell=state.outer.next 0 ∧ cell≠0
    · simp only [PaperRecordingFront.focus,ownerSource,branchSource,ho,ite_eq_left ht]
    · simp only [PaperRecordingFront.focus,ownerSource,branchSource,ho,ite_eq_right ht]

theorem branch_correct {width : Nat} (bits v cell front : Nat) (records : List Entry) (state : IndexedRefinement.State Nat)
    (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state) (hr : Cells bits state.outer)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : PaperMemberWordModel.Vertex bits v) (ht : PaperMemberWordModel.Cell bits cell) :
    Matches bits (meaning (branch width bits v cell front) c records) (branchSource state v cell front) := by
  by_cases hb : cell=front ∧ cell≠0
  · let erased := memberSource .erase state v 0
    let first := meaning (PaperMemberWordProgram.program width bits .erase v 0) c records
    have hf := member_correct bits .erase v 0 records state c hm hc hw hrow hv (zero_cell bits)
    have hl := member_correct bits .prepend v cell first.records erased.value first.cursor
      hf.represented hf.closed hw hrow hv ht
    have ht' := unit_answer bits (some cell) (PaperMemberWordProgram.program width bits .prepend v cell)
      first.records first.cursor _ hl hr
    have hout := unit_prefix bits (PaperMemberWordProgram.program width bits .erase v 0)
      (bind (PaperMemberWordProgram.program width bits .prepend v cell) (fun _ => .halt (some cell) 0)) records c erased _ hf ht'
    simpa only [branch,branchSource,ite_eq_left hb,erased,memberSource,PaperMemberWordProgram.source] using hout
  · simpa only [branch,branchSource,ite_eq_right hb] using pure_correct (width:=width) bits 0 none records state c hm hc hr

theorem owner_correct {width : Nat} (bits v : Nat) (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hr : Cells bits state.outer)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : PaperMemberWordModel.Vertex bits v) :
    Matches bits (meaning (afterOwner width bits v (state.members.owner v)) c records) (ownerSource state v) := by
  cases ho : state.members.owner v with
  | none => simpa only [afterOwner,ownerSource,ho] using pure_correct (width:=width) bits 0 none records state c hm hc hr
  | some cell =>
    have ht := hc.members.owners v cell (PaperMemberWordModel.vertex_bound bits v hv) ho
    have hb := branch_correct bits v cell (state.outer.next 0) records state (PaperLinearPolicy.choose c records.length)
      hm hc hr hw hrow hv ht
    have hout := read_prefix bits (PaperFrontWordRead.front width bits) (branch width bits v cell) records c _ _ 0 1 _
      (PaperFrontWordRead.front_meaning bits records state c hm hw) hb
    simpa only [afterOwner,ownerSource,ho,Nat.zero_add,Nat.add_comm 1] using hout

theorem program_correct {width : Nat} (bits v : Nat) (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hr : Cells bits state.outer)
    (hw : 2*bits+3≤width) (hrow : 1<2^bits) (hv : PaperMemberWordModel.Vertex bits v) :
    Matches bits (meaning (program width bits v) c records) (PaperRecordingFront.focus state v) := by
  have ht := owner_correct bits v records state (PaperLinearPolicy.choose c records.length) hm hc hr hw hrow hv
  have hs := read_prefix bits (PaperMemberWordModel.readOwner width bits v) (afterOwner width bits v) records c _ _ 0 1 _
    (PaperMemberWordModel.read_meaning bits v records state.members c hm.members hw hv) ht
  have hout := charge_correct bits 64 (bind (PaperMemberWordModel.readOwner width bits v) (afterOwner width bits v)) records c _ hs
  rw [source_guard]
  simpa only [program,Nat.zero_add,Nat.add_comm 1] using hout

theorem source_bounds (state : IndexedRefinement.State Nat) (v : Nat) :
    (PaperRecordingFront.focus state v).words≤1024 ∧ (PaperRecordingFront.focus state v).requests≤32 := by
  cases ho : state.members.owner v with
  | none => simp only [PaperRecordingFront.focus,ho];decide
  | some cell =>
    by_cases ht : cell=state.outer.next 0 ∧ cell≠0
    · have he := PaperMemberWordProgram.source_bounds .erase state.members v 0
      have hf := PaperMemberWordProgram.source_bounds .prepend (PaperRecordingCells.erase state.members v).value v cell
      change (PaperRecordingCells.erase state.members v).words≤256 ∧ (PaperRecordingCells.erase state.members v).requests≤11 at he
      change (PaperRecordingCells.prepend (PaperRecordingCells.erase state.members v).value v cell).words≤256 ∧
        (PaperRecordingCells.prepend (PaperRecordingCells.erase state.members v).value v cell).requests≤11 at hf
      simp only [PaperRecordingFront.focus,ho,ite_eq_left ht]
      omega
    · simp only [PaperRecordingFront.focus,ho,ite_eq_right ht];decide

end DynamicLexBFS.PaperFrontWordFocus
