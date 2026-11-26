module
public import WordHashWideInvoke

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashImagePreparation
open WordHashLookupPacket (Word word)
open WordHashCompiledBody (Program)
open WordHashWideMachine (Cell ROM)
open WordHashCodeCompile (size)

-- Source-construction units include dispatch, pointer/field moves, list cells
-- and typed ROM writes. Literal shared-word encoding remains separate.
def append {α : Type} : List α → List α → List α × Nat
  | [],right => (right,1)
  | head::rest,right =>
    let tail:=append rest right
    (head::tail.1,tail.2+4)

theorem append_erasure {α : Type} (left right : List α) : (append left right).1=left++right := by
  induction left with
  | nil => rfl
  | cons head rest ih => simp only [append,List.cons_append,ih]

theorem append_charge {α : Type} (left right : List α) : (append left right).2=4*left.length+1 := by
  induction left with
  | nil => rfl
  | cons head rest ih => simp only [append,List.length_cons,ih];omega

def sizeWork {width : Nat} : Program width → Nat
  | .skip => 1
  | .assign _ code | .store code => code.length+4
  | .sequence first second => sizeWork first+sizeWork second+2
  | .branch _ code yes no => code.length+sizeWork yes+sizeWork no+5

def expressions {width addressWidth : Nat} (start : Nat) : List (WordHashExpressionRegisters.Instruction width) → List (Cell width addressWidth) × Nat
  | [] => ([],1)
  | head::rest =>
    let tail:=expressions (start+1) rest
    (.expression head (word addressWidth (start+1))::tail.1,tail.2+12)

theorem expressions_erasure {width addressWidth : Nat} (start : Nat) (code : List (WordHashExpressionRegisters.Instruction width)) :
    (expressions (addressWidth:=addressWidth) start code).1=WordHashWideCompile.expressions width addressWidth start code := by
  induction code generalizing start with
  | nil => rfl
  | cons head rest ih => simp only [expressions,WordHashWideCompile.expressions,ih]

theorem expressions_charge {width addressWidth : Nat} (start : Nat) (code : List (WordHashExpressionRegisters.Instruction width)) :
    (expressions (addressWidth:=addressWidth) start code).2=12*code.length+1 := by
  induction code generalizing start with
  | nil => rfl
  | cons head rest ih => simp only [expressions,List.length_cons,ih];omega

def compile {width addressWidth : Nat} (start : Nat) (exit : Word addressWidth) : Program width → List (Cell width addressWidth) × Nat
  | .skip => ([.jump exit],8)
  | .assign location code =>
    let first:=expressions start code
    let joined:=append first.1 [.assign location exit]
    (joined.1,first.2+joined.2+12)
  | .store code =>
    let first:=expressions start code
    let joined:=append first.1 [.store exit]
    (joined.1,first.2+joined.2+12)
  | .sequence first second =>
    let before:=compile start (word addressWidth (start+size first)) first
    let after:=compile (start+size first) exit second
    let joined:=append before.1 after.1
    (joined.1,before.2+after.2+joined.2+2*sizeWork first+16)
  | .branch comparison code yes no =>
    let tested:=expressions start code
    let accepted:=compile (start+code.length+1) exit yes
    let rejected:=compile (start+code.length+1+size yes) exit no
    let branches:=append accepted.1 rejected.1
    let cell:=Cell.branch comparison (word addressWidth (start+code.length+1)) (word addressWidth (start+code.length+1+size yes))
    let joined:=append tested.1 (cell::branches.1)
    (joined.1,tested.2+accepted.2+rejected.2+branches.2+joined.2+4*(code.length+1)+2*sizeWork yes+32)

theorem compile_erasure {width addressWidth : Nat} (start : Nat) (exit : Word addressWidth) (program : Program width) :
    (compile start exit program).1=WordHashWideCompile.compile start exit program := by
  induction program generalizing start exit with
  | skip => rfl
  | assign | store => simp only [compile,WordHashWideCompile.compile,append_erasure,expressions_erasure]
  | sequence first second ihf ihs => simp only [compile,WordHashWideCompile.compile,append_erasure,ihf,ihs]
  | branch comparison code yes no ihy ihn =>
    simp only [compile,WordHashWideCompile.compile,append_erasure,expressions_erasure,ihy,ihn]

def budget {width : Nat} : Program width → Nat
  | .skip => 8
  | .assign _ code | .store code => 16*code.length+14
  | .sequence first second => budget first+budget second+4*size first+1+2*sizeWork first+16
  | .branch _ code yes no =>
    12*code.length+1+budget yes+budget no+(4*size yes+1)+(4*code.length+1)+4*(code.length+1)+2*sizeWork yes+32

theorem compile_charge {width addressWidth : Nat} (start : Nat) (exit : Word addressWidth) (program : Program width) :
    (compile start exit program).2=budget program := by
  induction program generalizing start exit with
  | skip => rfl
  | assign location code | store code =>
    simp only [compile,budget,append_charge,expressions_charge,expressions_erasure,WordHashWideCompile.expression_length]
    omega
  | sequence first second ihf ihs =>
    simp only [compile,budget,append_charge,compile_erasure,WordHashWideCompile.compile_length,ihf,ihs]
    omega
  | branch comparison code yes no ihy ihn =>
    simp only [compile,budget,append_charge,compile_erasure,WordHashWideCompile.compile_length,expressions_charge,
      expressions_erasure,WordHashWideCompile.expression_length,ihy,ihn]

def install {width addressWidth : Nat} : ROM width addressWidth → Nat → List (Cell width addressWidth) → ROM width addressWidth × Nat
  | rom,_,[] => (rom,1)
  | rom,start,head::rest =>
    let tail:=install (WordHashWideMachine.write rom (word addressWidth start) head) (start+1) rest
    (tail.1,tail.2+12)

theorem install_erasure {width addressWidth : Nat} (rom : ROM width addressWidth) (start : Nat) (cells : List (Cell width addressWidth)) :
    (install rom start cells).1=WordHashWideMachine.install rom start cells := by
  induction cells generalizing rom start with
  | nil => rfl
  | cons head rest ih => exact ih _ _

theorem install_charge {width addressWidth : Nat} (rom : ROM width addressWidth) (start : Nat) (cells : List (Cell width addressWidth)) :
    (install rom start cells).2=12*cells.length+1 := by
  induction cells generalizing rom start with
  | nil => rfl
  | cons head rest ih => simp only [install,List.length_cons,ih];omega

def prepare {width addressWidth : Nat} (program : Program width) : WordHashWideInvoke.Prepared width addressWidth × Nat :=
  let stop:=word addressWidth (size program)
  let built:=compile 0 stop program
  let loaded:=install (fun _=>.halt) 0 built.1
  (⟨loaded.1,stop,stop⟩,built.2+loaded.2+sizeWork program+16)

theorem prepare_erasure {width addressWidth : Nat} (program : Program width) :
    (prepare (addressWidth:=addressWidth) program).1=WordHashWideInvoke.prepare program := by
  simp only [prepare,WordHashWideInvoke.prepare,compile_erasure,install_erasure,WordHashWideMachine.image]

theorem prepare_charge {width addressWidth : Nat} (program : Program width) :
    (prepare (addressWidth:=addressWidth) program).2=budget program+12*size program+sizeWork program+17 := by
  simp only [prepare,compile_charge,install_charge,compile_erasure,WordHashWideCompile.compile_length]
  omega

-- This call includes typed image construction and invocation. Translation of
-- the incoming source ABI/caller body into Program is outside this interface.
def call {width addressWidth slots : Nat} (program : Program width) (state : WordHashCompiledBody.State width slots) :
    WordHashWideMachine.Machine width slots addressWidth × Nat :=
  let built:=prepare (addressWidth:=addressWidth) program
  let executed:=WordHashWideInvoke.invoke built.1 state
  (executed.1,built.2+executed.2)

theorem call_erasure {width addressWidth slots : Nat} (program : Program width) (state : WordHashCompiledBody.State width slots) :
    (call (addressWidth:=addressWidth) program state).1=
      (WordHashWideInvoke.invoke (WordHashWideInvoke.prepare (addressWidth:=addressWidth) program) state).1 := by
  simp only [call,prepare_erasure]

theorem call_correct {width addressWidth slots : Nat} (program : Program width) (state : WordHashCompiledBody.State width slots)
    (fits : size program<2^addressWidth) :
    (call (addressWidth:=addressWidth) program state).1=
      ⟨WordHashCompiledBody.run program state,word addressWidth (size program)⟩ := by
  exact (call_erasure _ _).trans (WordHashWideInvoke.invoke_correct _ _ fits)

theorem call_charge {width addressWidth slots : Nat} (program : Program width) (state : WordHashCompiledBody.State width slots)
    (fits : size program<2^addressWidth) :
    (call (addressWidth:=addressWidth) program state).2≤
      budget program+12*size program+sizeWork program+17+64*(WordHashCompiledBody.selected program state).2+1 := by
  have h:=WordHashWideInvoke.invoke_cost (addressWidth:=addressWidth) program state fits
  simp only [call,prepare_erasure,prepare_charge]
  omega

end DynamicLexBFS.WordHashImagePreparation
