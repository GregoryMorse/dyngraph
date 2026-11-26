module
public import WordHashFixedStack

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashFixedStackStep
open WordHashLookupPacket WordHashScalarLanguage WordHashFixedStack WordHashExpressionEncoding

def arithmetic {width : Nat} (opcode : Nat) (left right : Word width) : Word width :=
  match opcode with
  | 3 => word width (left.val+right.val)
  | 4 => word width (left.val-right.val)
  | _ => word width (left.val*right.val)

def binary {width : Nat} (opcode : Nat) (stack : State width) : State width :=
  if stack.height.val<2 then stack else push (pop (pop stack)) (arithmetic opcode (top (pop stack)) (top stack))

def load {width : Nat} (input : Input width) (stack : State width) : State width :=
  if stack.height.val=0 then stack else push (pop stack) ((input.data[(top stack).val]?).getD (word width 0))

def step {width : Nat} (input : Input width) (packet : Packet width) (instruction : Encoded width)
    (stack : State width) : State width :=
  match instruction.opcode.val with
  | 0 => push stack instruction.operand
  | 1 => push stack (WordHashScalarLanguage.get packet (registerDecode instruction.operand.val))
  | 2 => push stack input.count
  | 3 => binary 3 stack
  | 4 => binary 4 stack
  | 5 => binary 5 stack
  | _ => load input stack

theorem binary_view (width : Nat) (opcode : Nat) (stack : State width) (hw : 18<2^width) :
    view (binary opcode stack)=
      match view stack with
      | right::left::rest => arithmetic opcode left right::rest
      | _ => view stack := by
  have hl := view_length width stack
  by_cases hh : stack.height.val<2
  · simp only [binary,hh,ite_true]
    cases hs : view stack with
    | nil => rfl
    | cons right rest =>
      cases rest with
      | nil => rfl
      | cons left tail => simp only [hs,List.length_cons] at hl;omega
  · have hp : (pop (pop stack)).height.val<17 := by
      rw [pop_height,pop_height]
      have hb := stack.bounded;omega
    simp only [binary,hh,ite_false]
    rw [push_view width _ _ hw hp,pop_view,pop_view,top_view,top_view,pop_view]
    cases hs : view stack with
    | nil => simp only [hs,List.length_nil] at hl;omega
    | cons right rest =>
      cases rest with
      | nil => simp only [hs,List.length_cons,List.length_nil] at hl;omega
      | cons left tail => rfl

theorem load_view (width : Nat) (input : Input width) (stack : State width) (hw : 18<2^width) :
    view (load input stack)=
      match view stack with
      | address::rest => (input.data[address.val]?).getD (word width 0)::rest
      | _ => view stack := by
  have hl := view_length width stack
  by_cases hh : stack.height.val=0
  · simp only [load,hh,ite_true]
    have he : view stack=[] := by apply List.eq_nil_of_length_eq_zero;omega
    rw [he]
  · have hp : (pop stack).height.val<17 := by rw [pop_height];have hb := stack.bounded;omega
    simp only [load,hh,ite_false]
    rw [push_view width _ _ hw hp,pop_view,top_view]
    cases hs : view stack with
    | nil => simp only [hs,List.length_nil] at hl;omega
    | cons address rest => rfl

theorem push_refinement (width : Nat) (stack : State width) (value : Word width) (hw : 18<2^width)
    (hf : (value::view stack).length≤17) : view (push stack value)=value::view stack := by
  have hl := view_length width stack
  have hh : stack.height.val<17 := by simp only [List.length_cons] at hf;omega
  exact push_view width stack value hw hh

theorem refinement (width : Nat) (input : Input width) (packet : Packet width) (instruction : Encoded width)
    (stack : State width) (hw : 18<2^width)
    (hf : (WordHashExpressionEncoding.step input packet instruction (view stack)).length≤17) :
    view (step input packet instruction stack)=WordHashExpressionEncoding.step input packet instruction (view stack) := by
  cases hc : instruction.opcode.val with
  | zero =>
    simp only [step,WordHashExpressionEncoding.step,hc] at hf ⊢
    exact push_refinement width stack instruction.operand hw hf
  | succ c1 =>
    cases c1 with
    | zero =>
      simp only [step,WordHashExpressionEncoding.step,hc] at hf ⊢
      exact push_refinement width stack _ hw hf
    | succ c2 =>
      cases c2 with
      | zero =>
        simp only [step,WordHashExpressionEncoding.step,hc] at hf ⊢
        exact push_refinement width stack input.count hw hf
      | succ c3 =>
        cases c3 with
        | zero =>
          simp only [step,WordHashExpressionEncoding.step,hc]
          rw [binary_view width 3 stack hw]
          cases view stack with
          | nil => rfl
          | cons right rest => cases rest <;> rfl
        | succ c4 =>
          cases c4 with
          | zero =>
            simp only [step,WordHashExpressionEncoding.step,hc]
            rw [binary_view width 4 stack hw]
            cases view stack with
            | nil => rfl
            | cons right rest => cases rest <;> rfl
          | succ c5 =>
            cases c5 with
            | zero =>
              simp only [step,WordHashExpressionEncoding.step,hc]
              rw [binary_view width 5 stack hw]
              cases view stack with
              | nil => rfl
              | cons right rest => cases rest <;> rfl
            | succ c6 =>
              simp only [step,WordHashExpressionEncoding.step,hc]
              exact load_view width input stack hw

end DynamicLexBFS.WordHashFixedStackStep
