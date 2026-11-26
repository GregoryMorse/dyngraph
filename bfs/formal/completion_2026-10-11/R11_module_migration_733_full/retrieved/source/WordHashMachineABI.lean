module
public import WordHashResidentIR

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashMachineABI
open WordHashLookupPacket WordHashFlatControl
open WordHashFrameReadProgram (Field)
open WordHashScalarLanguage (Reg)
open WordHashWordProgram (Meta Context contextGet)

inductive Parameter where
  | bits | salt

-- Input ports, four context registers, two hash-parameter registers, ten packet
-- registers and fifteen frame registers. Heap is the separate RAM store.
structure Machine (width : Nat) where
  inputs : Context width
  context : Context width
  parameters : WordHashSeedMetadata.Params width
  packet : Packet width
  frame : Frame width
  heap : Word width → Word width

def contextPut {width : Nat} (context : Context width) (field : Meta) (value : Word width) : Context width :=
  match field with
  | .start => {context with start:=value}
  | .capacity => {context with capacity:=value}
  | .initialized => {context with initialized:=value}
  | .live => {context with live:=value}

def parameterGet {width : Nat} (parameters : WordHashSeedMetadata.Params width) : Parameter → Word width
  | .bits => parameters.bits
  | .salt => parameters.salt

def parameterPut {width : Nat} (parameters : WordHashSeedMetadata.Params width)
    (field : Parameter) (value : Word width) : WordHashSeedMetadata.Params width :=
  match field with
  | .bits => {parameters with bits:=value}
  | .salt => {parameters with salt:=value}

inductive Expr where
  | literal (value : Nat)
  | input (field : Meta)
  | context (field : Meta)
  | parameter (field : Parameter)
  | register (field : Reg)
  | frame (field : Field)
  | add (left right : Expr)
  | subtract (left right : Expr)
  | multiply (left right : Expr)
  | load (address : Expr)

def evaluate {width : Nat} (machine : Machine width) : Expr → Word width × Nat
  | .literal value => (word width value,1)
  | .input field => (contextGet machine.inputs field,1)
  | .context field => (contextGet machine.context field,1)
  | .parameter field => (parameterGet machine.parameters field,1)
  | .register field => (WordHashScalarLanguage.get machine.packet field,1)
  | .frame field => (WordHashFrameReadProgram.get machine.frame field,1)
  | .add left right =>
    let l:=evaluate machine left
    let r:=evaluate machine right
    (word width (l.1.val+r.1.val),l.2+r.2+1)
  | .subtract left right =>
    let l:=evaluate machine left
    let r:=evaluate machine right
    (word width (l.1.val-r.1.val),l.2+r.2+2)
  | .multiply left right =>
    let l:=evaluate machine left
    let r:=evaluate machine right
    (word width (l.1.val*r.1.val),l.2+r.2+1)
  | .load address =>
    let pointer:=evaluate machine address
    (machine.heap pointer.1,pointer.2+1)

def expressionWork : Expr → Nat
  | .literal _ | .input _ | .context _ | .parameter _ | .register _ | .frame _ => 1
  | .add left right | .multiply left right => expressionWork left+expressionWork right+1
  | .subtract left right => expressionWork left+expressionWork right+2
  | .load address => expressionWork address+1

theorem expression_work {width : Nat} (machine : Machine width) (expr : Expr) :
    (evaluate machine expr).2=expressionWork expr := by
  induction expr with
  | literal | input | context | parameter | register | frame => rfl
  | add left right ihl ihr | subtract left right ihl ihr | multiply left right ihl ihr =>
    simp only [evaluate,expressionWork,ihl,ihr]
  | load address ih => simp only [evaluate,expressionWork,ih]

inductive Test where
  | equal (left right : Expr)
  | less (left right : Expr)

def test {width : Nat} (machine : Machine width) : Test → Bool × Nat
  | .equal left right =>
    let l:=evaluate machine left
    let r:=evaluate machine right
    (decide (l.1.val=r.1.val),l.2+r.2+1)
  | .less left right =>
    let l:=evaluate machine left
    let r:=evaluate machine right
    (decide (l.1.val<r.1.val),l.2+r.2+1)

def testWork : Test → Nat
  | .equal left right | .less left right => expressionWork left+expressionWork right+1

theorem test_work {width : Nat} (machine : Machine width) (condition : Test) :
    (test machine condition).2=testWork condition := by
  cases condition <;> simp only [test,testWork,expression_work]

inductive Code where
  | skip
  | assign (field : Reg) (value : Expr)
  | setContext (field : Meta) (value : Expr)
  | setParameter (field : Parameter) (value : Expr)
  | setFrame (field : Field) (value : Expr)
  | store (address value : Expr)
  | sequence (first second : Code)
  | branch (condition : Test) (yes no : Code)

def run {width : Nat} : Code → Machine width → Machine width × Nat
  | .skip,machine => (machine,1)
  | .assign field expr,machine =>
    let value:=evaluate machine expr
    ({machine with packet:=WordHashScalarLanguage.put machine.packet field value.1},value.2+1)
  | .setContext field expr,machine =>
    let value:=evaluate machine expr
    ({machine with context:=contextPut machine.context field value.1},value.2+1)
  | .setParameter field expr,machine =>
    let value:=evaluate machine expr
    ({machine with parameters:=parameterPut machine.parameters field value.1},value.2+1)
  | .setFrame field expr,machine =>
    let value:=evaluate machine expr
    ({machine with frame:=WordHashFrameReadProgram.put machine.frame field value.1},value.2+1)
  | .store address expr,machine =>
    let pointer:=evaluate machine address
    let value:=evaluate machine expr
    ({machine with heap:=WordHashHeapSlices.write machine.heap pointer.1 value.1},pointer.2+value.2+1)
  | .sequence first second,machine =>
    let initial:=run first machine
    let final:=run second initial.1
    (final.1,initial.2+final.2+1)
  | .branch condition yes no,machine =>
    let checked:=test machine condition
    let selected:=if checked.1 then run yes machine else run no machine
    (selected.1,checked.2+selected.2+1)

def bound : Code → Nat
  | .skip => 1
  | .assign _ expr | .setContext _ expr | .setParameter _ expr | .setFrame _ expr => expressionWork expr+1
  | .store address expr => expressionWork address+expressionWork expr+1
  | .sequence first second => bound first+bound second+1
  | .branch condition yes no => testWork condition+max (bound yes) (bound no)+1

theorem work_bound {width : Nat} (machine : Machine width) (code : Code) : (run code machine).2≤bound code := by
  induction code generalizing machine with
  | skip => exact Nat.le_refl _
  | assign field expr | setContext field expr | setParameter field expr | setFrame field expr =>
    simp only [run,bound,expression_work];omega
  | store address expr => simp only [run,bound,expression_work];omega
  | sequence first second ihf ihs =>
    have hf:=ihf machine
    have hs:=ihs (run first machine).1
    simp only [run,bound];omega
  | branch condition yes no ihy ihn =>
    have hy:=ihy machine
    have hn:=ihn machine
    simp only [run,bound,test_work]
    split <;> omega

end DynamicLexBFS.WordHashMachineABI
