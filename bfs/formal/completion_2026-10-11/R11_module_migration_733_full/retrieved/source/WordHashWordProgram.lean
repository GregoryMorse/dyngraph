module
public import WordHashArenaInitialized

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordProgram
open WordHashLookupPacket
open WordHashScalarLanguage (Reg get put)

inductive Meta where
  | start | capacity | initialized | live

structure Context (width : Nat) where
  start : Word width
  capacity : Word width
  initialized : Word width
  live : Word width

def contextGet {width : Nat} (context : Context width) : Meta → Word width
  | .start => context.start
  | .capacity => context.capacity
  | .initialized => context.initialized
  | .live => context.live

structure Machine (width : Nat) where
  packet : Packet width
  memory : Word width → Word width

inductive Expr where
  | literal (value : Nat)
  | register (reg : Reg)
  | metadata (field : Meta)
  | add (left right : Expr)
  | subtract (left right : Expr)
  | multiply (left right : Expr)
  | load (address : Expr)

def evaluate {width : Nat} (context : Context width) (state : Machine width) : Expr → Word width × Nat
  | .literal value => (word width value,1)
  | .register reg => (get state.packet reg,1)
  | .metadata field => (contextGet context field,1)
  | .add left right =>
    let l:=evaluate context state left
    let r:=evaluate context state right
    (word width (l.1.val+r.1.val),l.2+r.2+1)
  | .subtract left right =>
    let l:=evaluate context state left
    let r:=evaluate context state right
    (word width (l.1.val-r.1.val),l.2+r.2+2)
  | .multiply left right =>
    let l:=evaluate context state left
    let r:=evaluate context state right
    (word width (l.1.val*r.1.val),l.2+r.2+1)
  | .load address =>
    let pointer:=evaluate context state address
    (state.memory pointer.1,pointer.2+1)

def expressionWork : Expr → Nat
  | .literal _ | .register _ | .metadata _ => 1
  | .add left right | .multiply left right => expressionWork left+expressionWork right+1
  | .subtract left right => expressionWork left+expressionWork right+2
  | .load address => expressionWork address+1

theorem expression_work {width : Nat} (context : Context width) (state : Machine width) (expression : Expr) :
    (evaluate context state expression).2=expressionWork expression := by
  induction expression with
  | literal | register | metadata => rfl
  | add left right ihl ihr | subtract left right ihl ihr | multiply left right ihl ihr =>
    simp only [evaluate,expressionWork,ihl,ihr]
  | load address ih => simp only [evaluate,expressionWork,ih]

inductive Test where
  | equal (left right : Expr)
  | less (left right : Expr)

def test {width : Nat} (context : Context width) (state : Machine width) : Test → Bool × Nat
  | .equal left right =>
    let l:=evaluate context state left
    let r:=evaluate context state right
    (decide (l.1.val=r.1.val),l.2+r.2+1)
  | .less left right =>
    let l:=evaluate context state left
    let r:=evaluate context state right
    (decide (l.1.val<r.1.val),l.2+r.2+1)

def testWork : Test → Nat
  | .equal left right | .less left right => expressionWork left+expressionWork right+1

theorem test_work {width : Nat} (context : Context width) (state : Machine width) (condition : Test) :
    (test context state condition).2=testWork condition := by
  cases condition <;> simp only [test,testWork,expression_work]

inductive Code where
  | skip
  | assign (reg : Reg) (expression : Expr)
  | store (address value : Expr)
  | sequence (first second : Code)
  | branch (condition : Test) (yes no : Code)

def run {width : Nat} (context : Context width) : Code → Machine width → Machine width × Nat
  | .skip,state => (state,1)
  | .assign reg expression,state =>
    let value:=evaluate context state expression
    ({state with packet:=put state.packet reg value.1},value.2+1)
  | .store address expression,state =>
    let pointer:=evaluate context state address
    let value:=evaluate context state expression
    ({state with memory:=WordHashHeapSlices.write state.memory pointer.1 value.1},pointer.2+value.2+1)
  | .sequence first second,state =>
    let initial:=run context first state
    let final:=run context second initial.1
    (final.1,initial.2+final.2+1)
  | .branch condition yes no,state =>
    let checked:=test context state condition
    let selected:=if checked.1 then run context yes state else run context no state
    (selected.1,checked.2+selected.2+1)

def bound : Code → Nat
  | .skip => 1
  | .assign _ expression => expressionWork expression+1
  | .store address expression => expressionWork address+expressionWork expression+1
  | .sequence first second => bound first+bound second+1
  | .branch condition yes no => testWork condition+max (bound yes) (bound no)+1

theorem work_bound {width : Nat} (context : Context width) (code : Code) (state : Machine width) :
    (run context code state).2≤bound code := by
  induction code generalizing state with
  | skip => exact Nat.le_refl _
  | assign reg expression => simp only [run,bound,expression_work];omega
  | store address expression => simp only [run,bound,expression_work];omega
  | sequence first second ihf ihs =>
    have hf:=ihf state
    have hs:=ihs (run context first state).1
    simp only [run,bound]
    omega
  | branch condition yes no ihy ihn =>
    have hy:=ihy state
    have hn:=ihn state
    simp only [run,bound,test_work]
    split <;> omega

end DynamicLexBFS.WordHashWordProgram
