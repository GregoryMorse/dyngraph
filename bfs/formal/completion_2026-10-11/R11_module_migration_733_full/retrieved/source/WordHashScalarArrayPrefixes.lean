module
public import WordHashScalarArrayRun

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashScalarArrayPrefixes
open WordHashScalarLanguage WordHashLookupPacket WordHashScalarArrayStep

def conditionCalls {width : Nat} (state : Packet width) : Test → List (Packet width × Expr)
  | .equal left right | .less left right => [(state,left),(state,right)]

def calls {width : Nat} (input : Input width) : Code → Packet width → List (Packet width × Expr)
  | .skip,_ => []
  | .assign _ expression,state => [(state,expression)]
  | .sequence first second,state => calls input first state++calls input second (WordHashScalarArrayStep.exec input first state)
  | .branch condition yes no,state => conditionCalls state condition++
      if WordHashScalarArrayStep.test input state condition then calls input yes state else calls input no state

theorem condition_bound (width : Nat) (state : Packet width) (condition : Test)
    (call : Packet width × Expr) (hm : call∈conditionCalls state condition) :
    expressionCost call.2≤testMaximum condition := by
  cases condition with
  | equal left right | less left right =>
    rcases List.mem_cons.mp hm with he | hr
    · subst call;exact Nat.le_max_left _ _
    · have he := List.mem_singleton.mp hr;subst call;exact Nat.le_max_right _ _

theorem calls_bound (width : Nat) (input : Input width) (code : Code) (state : Packet width)
    (call : Packet width × Expr) (hm : call∈calls input code state) :
    expressionCost call.2≤maximum code := by
  induction code generalizing state with
  | skip => cases hm
  | assign register expression =>
    have he := List.mem_singleton.mp hm;subst call;exact Nat.le_refl _
  | sequence first second ihf ihs =>
    rcases List.mem_append.mp hm with hf | hs
    · exact Nat.le_trans (ihf state hf) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ihs (WordHashScalarArrayStep.exec input first state) hs) (Nat.le_max_right _ _)
  | branch condition yes no ihy ihn =>
    rcases List.mem_append.mp hm with ht | hb
    · exact Nat.le_trans (condition_bound width state condition call ht) (Nat.le_max_left _ _)
    · split at hb
      · exact Nat.le_trans (Nat.le_trans (ihy state hb) (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
      · exact Nat.le_trans (Nat.le_trans (ihn state hb) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)

def loopCalls {width : Nat} : Nat → Input width → Packet width → List (Packet width × Expr)
  | 0,_,_ => []
  | budget+1,input,state => if pc state.pc.val=.done then [] else
      calls input WordHashScalarStep.code state++loopCalls budget input (WordHashScalarArrayStep.exec input WordHashScalarStep.code state)

theorem loop_bound (width budget : Nat) (input : Input width) (state : Packet width)
    (call : Packet width × Expr) (hm : call∈loopCalls budget input state) :
    expressionCost call.2≤17 := by
  induction budget generalizing state with
  | zero => cases hm
  | succ budget ih =>
    simp only [loopCalls] at hm
    split at hm
    · cases hm
    · rcases List.mem_append.mp hm with hs | hr
      · have h := calls_bound width input WordHashScalarStep.code state call hs
        rw [fixed_maximum] at h;exact h
      · exact ih _ hr

theorem operand_stack_bound (width budget : Nat) (input : Input width) (state : Packet width)
    (call : Packet width × Expr) (hm : call∈loopCalls budget input state) (hw : 18<2^width)
    (current : List (Word width))
    (hp : current∈WordHashExpressionArrayExec.prefixes input call.1
      (WordHashExpressionEncoding.program width call.2) ((WordHashExpressionEncoding.program width call.2).size+1)
      (word width 0) []) : current.length≤17 := by
  have hb := loop_bound width budget input state call hm
  have hf : (WordHashExpressionEncoding.program width call.2).size+1<2^width := by
    have h := WordHashExpressionEncoding.program_size_bound width call.2;omega
  exact Nat.le_trans (WordHashExpressionArrayExec.prefix_length width input call.1 call.2 (by omega) hf current hp) hb

end DynamicLexBFS.WordHashScalarArrayPrefixes
