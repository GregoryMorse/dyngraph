module
public import WordHashFlatPrimitive

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashExpressionRegisters
open WordHashLookupPacket
open WordHashFlatCaller (Store)
open WordHashMachineABI (Expr)

-- The private register bank is finite. Code is a read-only compiled list;
-- placement of that list and its program counter is a separate obligation.
abbrev Registers (width slots : Nat) := Fin (slots+1) → Word width
def slot (slots index : Nat) : Fin (slots+1) := ⟨index%(slots+1),Nat.mod_lt _ (by omega)⟩
def read {width slots : Nat} (registers : Registers width slots) (index : Nat) : Word width := registers (slot slots index)
def write {width slots : Nat} (registers : Registers width slots) (index : Nat) (value : Word width) : Registers width slots :=
  fun target=>if target=slot slots index then value else registers target

theorem read_write_same {width slots : Nat} (registers : Registers width slots) (index : Nat) (value : Word width) :
    read (write registers index value) index=value := by simp only [read,write,ite_true]

theorem read_write_other {width slots : Nat} (registers : Registers width slots) (index target : Nat)
    (value : Word width) (hi : index<slots+1) (ht : target<slots+1) (hne : target≠index) :
    read (write registers index value) target=read registers target := by
  have h : slot slots target≠slot slots index := by
    intro he
    have hv:=congrArg Fin.val he
    simp only [slot,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt ht] at hv
    exact hne hv
  simp only [read,write,h,ite_false]

inductive Operation where
  | add | subtract | multiply

def calculate {width : Nat} : Operation → Word width → Word width → Word width
  | .add,left,right => word width (left.val+right.val)
  | .subtract,left,right => word width (left.val-right.val)
  | .multiply,left,right => word width (left.val*right.val)

inductive Instruction (width : Nat) where
  | literal (destination : Nat) (value : Word width)
  | register (destination : Nat) (location : WordHashCallerIR.Location)
  | binary (operation : Operation) (destination left right : Nat)
  | load (destination address : Nat)

def execute {width slots : Nat} (store : Store width) : Instruction width → Registers width slots → Registers width slots
  | .literal destination value,registers => write registers destination value
  | .register destination location,registers => write registers destination (store.registers location)
  | .binary operation destination left right,registers => write registers destination
      (calculate operation (read registers left) (read registers right))
  | .load destination address,registers => write registers destination (store.heap (read registers address))

def run {width slots : Nat} (store : Store width) : List (Instruction width) → Registers width slots → Registers width slots
  | [],registers => registers
  | head::rest,registers => run store rest (execute store head registers)

theorem run_append {width slots : Nat} (store : Store width) (first second : List (Instruction width))
    (registers : Registers width slots) : run store (first++second) registers=run store second (run store first registers) := by
  induction first generalizing registers with
  | nil => rfl
  | cons head rest ih => exact ih _

def depth : Expr → Nat
  | .literal _ | .input _ | .context _ | .parameter _ | .register _ | .frame _ => 1
  | .add left right | .subtract left right | .multiply left right => max (depth left) (1+depth right)
  | .load address => depth address

theorem depth_positive (expr : Expr) : 1≤depth expr := by
  induction expr <;> simp only [depth] <;> omega

def combine {width : Nat} (base : Nat) (operation : Operation) (left right : List (Instruction width)) : List (Instruction width) :=
  (left++right)++[.binary operation base base (base+1)]

def compile (width base : Nat) : Expr → List (Instruction width)
  | .literal value => [.literal base (word width value)]
  | .input field => [.register base (.input field)]
  | .context field => [.register base (.context field)]
  | .parameter field => [.register base (.parameter field)]
  | .register field => [.register base (.packet false field)]
  | .frame field => [.register base (.frame .current field)]
  | .add left right => combine base .add (compile width base left) (compile width (base+1) right)
  | .subtract left right => combine base .subtract (compile width base left) (compile width (base+1) right)
  | .multiply left right => combine base .multiply (compile width base left) (compile width (base+1) right)
  | .load address => compile width base address++[.load base base]

def PreservesBelow {width slots : Nat} (base : Nat) (before after : Registers width slots) : Prop :=
  ∀ index,index<base → read after index=read before index

theorem write_preserves {width slots : Nat} (registers : Registers width slots) (base : Nat) (value : Word width)
    (hb : base<slots+1) : PreservesBelow base registers (write registers base value) := by
  intro index hi
  exact read_write_other registers base index value hb (by omega) (by omega)

theorem combine_correct {width slots : Nat} (store : Store width) (base : Nat) (operation : Operation)
    (left right : List (Instruction width)) (registers : Registers width slots) (l r : Word width)
    (hb : base<slots+1)
    (hl : read (run store left registers) base=l ∧ PreservesBelow base registers (run store left registers))
    (hr : read (run store right (run store left registers)) (base+1)=r ∧
      PreservesBelow (base+1) (run store left registers) (run store right (run store left registers))) :
    read (run store (combine base operation left right) registers) base=calculate operation l r ∧
      PreservesBelow base registers (run store (combine base operation left right) registers) := by
  have hk:=hr.2 base (by omega)
  simp only [combine,run_append,run,execute]
  constructor
  · rw [read_write_same,hk,hl.1,hr.1]
  · intro index hi
    rw [read_write_other _ base index _ hb (by omega) (by omega),hr.2 index (by omega),hl.2 index hi]

theorem compile_correct {width slots : Nat} (store : Store width) (base : Nat) (expr : Expr)
    (registers : Registers width slots) (hspace : base+depth expr≤slots+1) :
    read (run store (compile width base expr) registers) base=WordHashFlatABI.evaluate store expr ∧
      PreservesBelow base registers (run store (compile width base expr) registers) := by
  induction expr generalizing base registers with
  | literal | input | context | parameter | register | frame =>
    have hb : base<slots+1 := by simp only [depth] at hspace;omega
    exact ⟨read_write_same _ _ _,write_preserves _ _ _ hb⟩
  | add left right ihl ihr | subtract left right ihl ihr | multiply left right ihl ihr =>
    have hleft : base+depth left≤slots+1 := by simp only [depth] at hspace;omega
    have hright : base+1+depth right≤slots+1 := by simp only [depth] at hspace;omega
    have hl:=ihl base registers hleft
    have hr:=ihr (base+1) (run store (compile width base left) registers) hright
    exact combine_correct store base _ _ _ registers _ _ (by have hp:=depth_positive left;omega) hl hr
  | load address ih =>
    have ha:=ih base registers hspace
    have hb : base<slots+1 := by have hp:=depth_positive address;change base+depth address≤slots+1 at hspace;omega
    simp only [compile,run_append,run,execute,WordHashFlatABI.evaluate]
    constructor
    · rw [read_write_same,ha.1]
    · intro index hi
      rw [read_write_other _ base index _ hb (by omega) (by omega),ha.2 index hi]

-- All operands of executed instructions are within this finite register bank.
def Fits {width : Nat} (capacity : Nat) : Instruction width → Prop
  | .literal destination _ | .register destination _ => destination<capacity
  | .binary _ destination left right => destination<capacity ∧ left<capacity ∧ right<capacity
  | .load destination address => destination<capacity ∧ address<capacity

theorem compile_fits (width base capacity : Nat) (expr : Expr) (hspace : base+depth expr≤capacity) :
    ∀ instruction,instruction∈compile width base expr → Fits capacity instruction := by
  induction expr generalizing base with
  | literal | input | context | parameter | register | frame =>
    intro instruction hi
    simp only [compile,List.mem_singleton] at hi
    subst instruction
    simp only [Fits]
    simp only [depth] at hspace;omega
  | add left right ihl ihr | subtract left right ihl ihr | multiply left right ihl ihr =>
    have hleft : base+depth left≤capacity := by simp only [depth] at hspace;omega
    have hright : base+1+depth right≤capacity := by simp only [depth] at hspace;omega
    intro instruction hi
    simp only [compile,combine,List.mem_append,List.mem_singleton] at hi
    rcases hi with (hi|hi)|hi
    · exact ihl base hleft instruction hi
    · exact ihr (base+1) hright instruction hi
    · subst instruction
      have hp:=depth_positive right
      simp only [Fits];constructor
      · omega
      · constructor <;> omega
  | load address ih =>
    have ha:=ih base hspace
    intro instruction hi
    simp only [compile,List.mem_append,List.mem_singleton] at hi
    rcases hi with hi|hi
    · exact ha instruction hi
    · subst instruction
      have hp:=depth_positive address
      change base+depth address≤capacity at hspace
      simp only [Fits];constructor <;> omega

def instructionWork {width : Nat} : Instruction width → Nat
  | .binary .subtract _ _ _ => 2
  | _ => 1

def work {width : Nat} (code : List (Instruction width)) : Nat := (code.map instructionWork).sum

theorem work_append {width : Nat} (first second : List (Instruction width)) : work (first++second)=work first+work second := by
  simp only [work,List.map_append,List.sum_append]

theorem compile_work (width base : Nat) (expr : Expr) : work (compile width base expr)=WordHashMachineABI.expressionWork expr := by
  induction expr generalizing base with
  | literal | input | context | parameter | register | frame => rfl
  | add left right ihl ihr | subtract left right ihl ihr | multiply left right ihl ihr =>
    simp only [compile,combine]
    rw [work_append,work_append,ihl,ihr]
    rfl
  | load address ih =>
    simp only [compile]
    rw [work_append,ih]
    rfl

theorem instruction_positive {width : Nat} (instruction : Instruction width) : 1≤instructionWork instruction := by
  cases instruction with
  | binary operation => cases operation <;> simp only [instructionWork] <;> omega
  | literal | register | load => exact Nat.le_refl _

theorem length_le_work {width : Nat} (code : List (Instruction width)) : code.length≤work code := by
  induction code with
  | nil => exact Nat.le_refl _
  | cons head rest ih =>
    have hp:=instruction_positive head
    simp only [List.length_cons,work,List.map_cons,List.sum_cons] at *
    omega

theorem compile_length (width base : Nat) (expr : Expr) :
    (compile width base expr).length≤WordHashMachineABI.expressionWork expr := by
  rw [←compile_work width base expr]
  exact length_le_work _

theorem depth_le_work (expr : Expr) : depth expr≤WordHashMachineABI.expressionWork expr := by
  induction expr <;> simp only [depth,WordHashMachineABI.expressionWork] <;> omega

-- One expression can always execute with depth(expr)+1 private words.
-- The immutable input Store is shared; there is no second data-memory bank.
def evaluate {width : Nat} (store : Store width) (expr : Expr) : Word width :=
  read (run store (compile width 0 expr) (fun _ : Fin (depth expr+1)=>word width 0)) 0

theorem evaluate_correct {width : Nat} (store : Store width) (expr : Expr) :
    evaluate store expr=WordHashFlatABI.evaluate store expr :=
  (compile_correct store 0 expr (fun _ : Fin (depth expr+1)=>word width 0) (by omega)).1

def instructionTrace {width : Nat} : Instruction width → List WordHashFlatPrimitive.Primitive
  | .literal _ _ => [.dispatch,.operand,.literal,.operand,.write]
  | .register _ _ => [.dispatch,.operand,.read,.operand,.write]
  | .binary .add _ _ _ => [.dispatch,.operand,.read,.operand,.read,.add,.operand,.write]
  | .binary .subtract _ _ _ => [.dispatch,.operand,.read,.operand,.read,.compare,.branch,.subtract,.operand,.write]
  | .binary .multiply _ _ _ => [.dispatch,.operand,.read,.operand,.read,.multiply,.operand,.write]
  | .load _ _ => [.dispatch,.operand,.read,.load,.operand,.write]

def trace {width : Nat} (code : List (Instruction width)) : List WordHashFlatPrimitive.Primitive := code.flatMap instructionTrace

theorem instruction_trace_bound {width : Nat} (instruction : Instruction width) :
    (instructionTrace instruction).length≤12*instructionWork instruction := by
  cases instruction with
  | binary operation => cases operation <;> simp only [instructionTrace,instructionWork,List.length_cons,List.length_nil] <;> omega
  | literal | register | load => simp only [instructionTrace,instructionWork,List.length_cons,List.length_nil] <;> omega

theorem trace_bound {width : Nat} (code : List (Instruction width)) : (trace code).length≤12*work code := by
  induction code with
  | nil => exact Nat.le_refl _
  | cons head rest ih =>
    have hh:=instruction_trace_bound head
    simp only [trace,List.flatMap_cons,List.length_append,work,List.map_cons,List.sum_cons] at *
    omega

theorem compile_trace_bound (width base : Nat) (expr : Expr) :
    (trace (compile width base expr)).length≤12*WordHashMachineABI.expressionWork expr := by
  rw [←compile_work width base expr]
  exact trace_bound _

end DynamicLexBFS.WordHashExpressionRegisters
