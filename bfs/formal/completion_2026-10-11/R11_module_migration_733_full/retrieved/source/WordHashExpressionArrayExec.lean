module
public import WordHashExpressionEncoding

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashExpressionArrayExec
open WordHashScalarLanguage WordHashLookupPacket WordHashExpressionVM WordHashExpressionEncoding

def run {width : Nat} (input : Input width) (state : Packet width) (code : Array (Encoded width)) :
    Nat → Word width → List (Word width) → List (Word width)
  | 0,_,stack => stack
  | budget+1,cursor,stack =>
      match code[cursor.val]? with
      | none => stack
      | some instruction => run input state code budget (word width (cursor.val+1)) (WordHashExpressionEncoding.step input state instruction stack)

def prefixes {width : Nat} (input : Input width) (state : Packet width) (code : Array (Encoded width)) :
    Nat → Word width → List (Word width) → List (List (Word width))
  | 0,_,stack => [stack]
  | budget+1,cursor,stack =>
      match code[cursor.val]? with
      | none => [stack]
      | some instruction => stack::prefixes input state code budget (word width (cursor.val+1))
          (WordHashExpressionEncoding.step input state instruction stack)

theorem refinement (width : Nat) (input : Input width) (state : Packet width)
    (before rest : List (Instruction width)) (stack : List (Word width))
    (hw : 10<2^width) (hc : (before++rest).length+1<2^width) :
    run input state (((before++rest).map (encodeInstruction width)).toArray) (rest.length+1) (word width before.length) stack=
      WordHashExpressionVM.exec input state rest stack ∧
    prefixes input state (((before++rest).map (encodeInstruction width)).toArray) (rest.length+1) (word width before.length) stack=
      WordHashExpressionVM.prefixes input state rest stack := by
  induction rest generalizing before stack with
  | nil =>
    have hb : before.length<2^width := by simp only [List.append_nil] at hc;omega
    have hs : ((before.map (encodeInstruction width)).toArray).size≤before.length := by
      simp only [List.size_toArray,List.length_map,Nat.le_refl]
    simp only [List.append_nil,run,prefixes,word_value width _ hb,
      Array.getElem?_eq_none hs,WordHashExpressionVM.exec,WordHashExpressionVM.prefixes]
    exact ⟨True.intro,True.intro⟩
  | cons instruction rest ih =>
    have hb : before.length<2^width := by simp only [List.length_append,List.length_cons] at hc;omega
    have hr : (((before++instruction::rest).map (encodeInstruction width)).toArray)[(word width before.length).val]?=
        some (encodeInstruction width instruction) := by
      simp only [word_value width _ hb,List.getElem?_toArray,List.getElem?_map,
        List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero,Option.map_some]
    simp only [word_value width _ hb] at hr
    have ht := ih (before++[instruction]) (WordHashExpressionVM.step input state instruction stack) (by
      simp only [List.length_append,List.length_cons,List.length_nil] at hc ⊢;omega)
    simp only [List.length_cons]
    rw [run,prefixes]
    simp only [hr,word_value width _ hb,step_refinement width input state instruction stack hw]
    rw [WordHashExpressionVM.exec,WordHashExpressionVM.prefixes]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,List.append_assoc,List.singleton_append] at ht
    exact ⟨ht.1,congrArg (fun tail => stack::tail) ht.2⟩

def evaluate (width : Nat) (input : Input width) (state : Packet width) (expression : Expr) : Word width :=
  (run input state (program width expression) ((program width expression).size+1) (word width 0) []).head?.getD (word width 0)

theorem evaluate_result (width : Nat) (input : Input width) (state : Packet width) (expression : Expr)
    (hw : 10<2^width) (hc : (program width expression).size+1<2^width) :
    evaluate width input state expression=eval input state expression := by
  have h := (refinement width input state [] (compile width expression) [] hw (by
    simpa only [List.nil_append,program_size] using hc)).1
  simp only [List.nil_append,List.length_nil] at h
  rw [←program_size] at h
  change run input state (program width expression) ((program width expression).size+1) (word width 0) []=
    WordHashExpressionVM.exec input state (compile width expression) [] at h
  dsimp only [evaluate]
  rw [h,WordHashExpressionVM.result]
  rfl

theorem prefix_length (width : Nat) (input : Input width) (state : Packet width) (expression : Expr)
    (hw : 10<2^width) (hc : (program width expression).size+1<2^width)
    (current : List (Word width))
    (hm : current∈prefixes input state (program width expression) ((program width expression).size+1) (word width 0) []) :
    current.length≤expressionCost expression := by
  have h := (refinement width input state [] (compile width expression) [] hw (by
    simpa only [List.nil_append,program_size] using hc)).2
  simp only [List.nil_append,List.length_nil] at h
  rw [←program_size] at h
  change prefixes input state (program width expression) ((program width expression).size+1) (word width 0) []=
    WordHashExpressionVM.prefixes input state (compile width expression) [] at h
  rw [h] at hm
  simpa only [List.length_nil,Nat.zero_add] using WordHashExpressionVM.compiled_prefix_length width input state expression [] current hm

end DynamicLexBFS.WordHashExpressionArrayExec
