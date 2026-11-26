module
public import WordHashFrameReadProgram

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashResidentIR
open WordHashLookupPacket WordHashFlatControl
open WordHashFrameReadProgram (Field get put)
open WordHashWordProgram (Context Meta contextGet)

-- A finite-register word language: input/output are the resident fifteen
-- control words. No semantic State, layout decoder or hash function is input.
inductive Expr where
  | literal (value : Nat)
  | field (name : Field)
  | metadata (name : Meta)

def evaluate {width : Nat} (context : Context width) (frame : Frame width) : Expr → Word width × Nat
  | .literal value => (word width value,1)
  | .field name => (get frame name,1)
  | .metadata name => (contextGet context name,1)

inductive Test where
  | equal (left right : Expr)
  | less (left right : Expr)

def test {width : Nat} (context : Context width) (frame : Frame width) : Test → Bool × Nat
  | .equal left right =>
    let l:=evaluate context frame left
    let r:=evaluate context frame right
    (decide (l.1.val=r.1.val),l.2+r.2+1)
  | .less left right =>
    let l:=evaluate context frame left
    let r:=evaluate context frame right
    (decide (l.1.val<r.1.val),l.2+r.2+1)

theorem expression_work {width : Nat} (context : Context width) (frame : Frame width) (expr : Expr) :
    (evaluate context frame expr).2=1 := by cases expr <;> rfl

theorem test_work {width : Nat} (context : Context width) (frame : Frame width) (condition : Test) :
    (test context frame condition).2=3 := by
  cases condition <;> simp only [test,expression_work]

inductive Code where
  | skip
  | assign (field : Field) (value : Expr)
  | sequence (first second : Code)
  | branch (condition : Test) (yes no : Code)

def run {width : Nat} (context : Context width) : Code → Frame width → Frame width × Nat
  | .skip,frame => (frame,1)
  | .assign field expr,frame =>
    let value:=evaluate context frame expr
    (put frame field value.1,value.2+1)
  | .sequence first second,frame =>
    let initial:=run context first frame
    let final:=run context second initial.1
    (final.1,initial.2+final.2+1)
  | .branch condition yes no,frame =>
    let checked:=test context frame condition
    let selected:=if checked.1 then run context yes frame else run context no frame
    (selected.1,checked.2+selected.2+1)

def bound : Code → Nat
  | .skip => 1
  | .assign _ _ => 2
  | .sequence first second => bound first+bound second+1
  | .branch _ yes no => max (bound yes) (bound no)+4

theorem work_bound {width : Nat} (context : Context width) (code : Code) (frame : Frame width) :
    (run context code frame).2≤bound code := by
  induction code generalizing frame with
  | skip => exact Nat.le_refl _
  | assign field expr => simp only [run,bound,expression_work];omega
  | sequence first second ihf ihs =>
    have hf:=ihf frame
    have hs:=ihs (run context first frame).1
    simp only [run,bound]
    omega
  | branch condition yes no ihy ihn =>
    have hy:=ihy frame
    have hn:=ihn frame
    simp only [run,bound,test_work]
    split <;> omega

def sequence : List Code → Code
  | [] => .skip
  | head::tail => .sequence head (sequence tail)

theorem sequence_bound (instructions : List Code) :
    bound (sequence instructions)=(instructions.map bound).sum+instructions.length+1 := by
  induction instructions with
  | nil => rfl
  | cons head tail ih =>
    simp only [sequence,bound,List.map_cons,List.sum_cons,List.length_cons,ih]
    omega

theorem assign_output {width : Nat} (context : Context width) (frame : Frame width) (field : Field) (expr : Expr) :
    get (run context (.assign field expr) frame).1 field=(evaluate context frame expr).1 :=
  WordHashFrameReadProgram.get_put _ _ _

end DynamicLexBFS.WordHashResidentIR
