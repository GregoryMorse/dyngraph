module
public import WordHashExpressionVM

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashExpressionEncoding
open WordHashScalarLanguage WordHashLookupPacket WordHashExpressionVM

def registerCode : Reg → Nat
  | .control => 0
  | .fuel => 1
  | .cursor => 2
  | .query => 3
  | .nodeTag => 4
  | .key => 5
  | .value => 6
  | .next => 7
  | .answerTag => 8
  | .answer => 9

def registerDecode : Nat → Reg
  | 0 => .control
  | 1 => .fuel
  | 2 => .cursor
  | 3 => .query
  | 4 => .nodeTag
  | 5 => .key
  | 6 => .value
  | 7 => .next
  | 8 => .answerTag
  | _ => .answer

theorem register_bound (register : Reg) : registerCode register≤9 := by cases register <;> decide

theorem register_identity (register : Reg) : registerDecode (registerCode register)=register := by cases register <;> rfl

structure Encoded (width : Nat) where
  opcode : Word width
  operand : Word width

def encodeInstruction (width : Nat) : Instruction width → Encoded width
  | .immediate value => ⟨word width 0,value⟩
  | .register register => ⟨word width 1,word width (registerCode register)⟩
  | .count => ⟨word width 2,word width 0⟩
  | .add => ⟨word width 3,word width 0⟩
  | .subtract => ⟨word width 4,word width 0⟩
  | .multiply => ⟨word width 5,word width 0⟩
  | .load => ⟨word width 6,word width 0⟩

def step {width : Nat} (input : Input width) (state : Packet width) (instruction : Encoded width)
    (stack : List (Word width)) : List (Word width) :=
  match instruction.opcode.val with
  | 0 => instruction.operand::stack
  | 1 => WordHashScalarLanguage.get state (registerDecode instruction.operand.val)::stack
  | 2 => input.count::stack
  | 3 => match stack with
      | right::left::rest => word width (left.val+right.val)::rest
      | _ => stack
  | 4 => match stack with
      | right::left::rest => word width (left.val-right.val)::rest
      | _ => stack
  | 5 => match stack with
      | right::left::rest => word width (left.val*right.val)::rest
      | _ => stack
  | _ => match stack with
      | address::rest => (input.data[address.val]?).getD (word width 0)::rest
      | _ => stack

theorem step_refinement (width : Nat) (input : Input width) (state : Packet width)
    (instruction : Instruction width) (stack : List (Word width)) (hw : 10<2^width) :
    step input state (encodeInstruction width instruction) stack=WordHashExpressionVM.step input state instruction stack := by
  have hc : ∀ value,value≤9 → (word width value).val=value := by intro value hb;apply word_value;omega
  cases instruction with
  | immediate value => simp only [encodeInstruction,step,hc 0 (by omega),WordHashExpressionVM.step]
  | register register =>
    simp only [encodeInstruction,step,hc 1 (by omega),hc _ (register_bound register),register_identity,WordHashExpressionVM.step]
  | count => simp only [encodeInstruction,step,hc 2 (by omega),WordHashExpressionVM.step]
  | add =>
    simp only [encodeInstruction,step,hc 3 (by omega),WordHashExpressionVM.step]
    cases stack with
    | nil => rfl
    | cons first rest => cases rest <;> rfl
  | subtract =>
    simp only [encodeInstruction,step,hc 4 (by omega),WordHashExpressionVM.step]
    cases stack with
    | nil => rfl
    | cons first rest => cases rest <;> rfl
  | multiply =>
    simp only [encodeInstruction,step,hc 5 (by omega),WordHashExpressionVM.step]
    cases stack with
    | nil => rfl
    | cons first rest => cases rest <;> rfl
  | load => simp only [encodeInstruction,step,hc 6 (by omega),WordHashExpressionVM.step];cases stack <;> rfl

def program (width : Nat) (expression : Expr) : Array (Encoded width) :=
  ((compile width expression).map (encodeInstruction width)).toArray

theorem program_size (width : Nat) (expression : Expr) : (program width expression).size=(compile width expression).length := by
  simp only [program,List.size_toArray,List.length_map]

theorem program_size_bound (width : Nat) (expression : Expr) : (program width expression).size≤expressionCost expression := by
  rw [program_size]
  exact WordHashExpressionVM.length_bound width expression

end DynamicLexBFS.WordHashExpressionEncoding
