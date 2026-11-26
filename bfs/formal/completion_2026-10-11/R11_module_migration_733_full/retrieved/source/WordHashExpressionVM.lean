module
public import WordHashScalarLanguage

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashExpressionVM
open WordHashScalarLanguage WordHashLookupPacket

inductive Instruction (width : Nat) where
  | immediate (value : Word width)
  | register (register : Reg)
  | count
  | add
  | subtract
  | multiply
  | load

def step {width : Nat} (input : Input width) (state : Packet width) :
    Instruction width → List (Word width) → List (Word width)
  | .immediate value,stack => value::stack
  | .register register,stack => WordHashScalarLanguage.get state register::stack
  | .count,stack => input.count::stack
  | .add,right::left::rest => word width (left.val+right.val)::rest
  | .subtract,right::left::rest => word width (left.val-right.val)::rest
  | .multiply,right::left::rest => word width (left.val*right.val)::rest
  | .load,address::rest => (input.data[address.val]?).getD (word width 0)::rest
  | _,stack => stack

def exec {width : Nat} (input : Input width) (state : Packet width) :
    List (Instruction width) → List (Word width) → List (Word width)
  | [],stack => stack
  | instruction::rest,stack => exec input state rest (step input state instruction stack)

def compile (width : Nat) : Expr → List (Instruction width)
  | .immediate value => [.immediate (word width value)]
  | .register register => [.register register]
  | .count => [.count]
  | .add left right => compile width left++compile width right++[.add]
  | .subtract left right => compile width left++compile width right++[.subtract]
  | .multiply left right => compile width left++compile width right++[.multiply]
  | .load address => compile width address++[.load]

theorem exec_append (width : Nat) (input : Input width) (state : Packet width)
    (first second : List (Instruction width)) (stack : List (Word width)) :
    exec input state (first++second) stack=exec input state second (exec input state first stack) := by
  induction first generalizing stack with
  | nil => rfl
  | cons instruction rest ih => exact ih (step input state instruction stack)

theorem result (width : Nat) (input : Input width) (state : Packet width) (expression : Expr)
    (stack : List (Word width)) :
    exec input state (compile width expression) stack=eval input state expression::stack := by
  induction expression generalizing stack with
  | immediate value => rfl
  | register register => rfl
  | count => rfl
  | add left right ihl ihr | subtract left right ihl ihr | multiply left right ihl ihr =>
    simp only [compile,exec_append,ihl,ihr,exec,step,eval]
  | load address ih => simp only [compile,exec_append,ih,exec,step,eval]

theorem length_bound (width : Nat) (expression : Expr) :
    (compile width expression).length≤expressionCost expression := by
  induction expression with
  | immediate literal | register register | count => change 1≤2;decide
  | add left right ihl ihr | subtract left right ihl ihr | multiply left right ihl ihr =>
    simp only [compile,List.length_append,List.length_cons,List.length_nil,expressionCost]
    omega
  | load address ih =>
    simp only [compile,List.length_append,List.length_cons,List.length_nil,expressionCost]
    omega

def prefixes {width : Nat} (input : Input width) (state : Packet width) :
    List (Instruction width) → List (Word width) → List (List (Word width))
  | [],stack => [stack]
  | instruction::rest,stack => stack::prefixes input state rest (step input state instruction stack)

theorem step_length (width : Nat) (input : Input width) (state : Packet width)
    (instruction : Instruction width) (stack : List (Word width)) :
    (step input state instruction stack).length≤stack.length+1 := by
  cases instruction <;> cases stack with
  | nil => simp only [step,List.length_nil,List.length_cons];omega
  | cons first rest =>
    cases rest <;> simp only [step,List.length_cons,List.length_nil] <;> omega

theorem prefix_length (width : Nat) (input : Input width) (state : Packet width)
    (instructions : List (Instruction width)) (stack current : List (Word width))
    (hc : current∈prefixes input state instructions stack) :
    current.length≤stack.length+instructions.length := by
  induction instructions generalizing stack with
  | nil =>
    have he : current=stack := List.mem_singleton.mp hc
    subst current;omega
  | cons instruction rest ih =>
    rcases List.mem_cons.mp hc with he | hr
    · subst current;simp only [List.length_cons];omega
    · have hb := ih (step input state instruction stack) hr
      have hs := step_length width input state instruction stack
      simp only [List.length_cons]
      omega

theorem compiled_prefix_length (width : Nat) (input : Input width) (state : Packet width)
    (expression : Expr) (stack current : List (Word width))
    (hc : current∈prefixes input state (compile width expression) stack) :
    current.length≤stack.length+expressionCost expression :=
  Nat.le_trans (prefix_length width input state _ stack current hc)
    (Nat.add_le_add_left (length_bound width expression) stack.length)

end DynamicLexBFS.WordHashExpressionVM
