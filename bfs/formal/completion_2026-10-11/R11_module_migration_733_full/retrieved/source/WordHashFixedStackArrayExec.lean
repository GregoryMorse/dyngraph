module
public import WordHashFixedStackStep

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashFixedStackArrayExec
open WordHashLookupPacket WordHashScalarLanguage WordHashFixedStack WordHashExpressionEncoding

def run {width : Nat} (input : Input width) (packet : Packet width) (code : Array (Encoded width)) :
    Nat → Word width → State width → State width
  | 0,_,stack => stack
  | budget+1,cursor,stack => match code[cursor.val]? with
      | none => stack
      | some instruction => run input packet code budget (word width (cursor.val+1))
          (WordHashFixedStackStep.step input packet instruction stack)

def prefixes {width : Nat} (input : Input width) (packet : Packet width) (code : Array (Encoded width)) :
    Nat → Word width → State width → List (State width)
  | 0,_,stack => [stack]
  | budget+1,cursor,stack => match code[cursor.val]? with
      | none => [stack]
      | some instruction => stack::prefixes input packet code budget (word width (cursor.val+1))
          (WordHashFixedStackStep.step input packet instruction stack)

theorem initial_mem (width budget : Nat) (input : Input width) (packet : Packet width) (code : Array (Encoded width))
    (cursor : Word width) (stack : List (Word width)) :
    stack∈WordHashExpressionArrayExec.prefixes input packet code budget cursor stack := by
  cases budget with
  | zero => exact List.mem_cons_self
  | succ budget =>
    rw [WordHashExpressionArrayExec.prefixes]
    cases code[cursor.val]? <;> exact List.mem_cons_self

theorem refinement (width budget : Nat) (input : Input width) (packet : Packet width) (code : Array (Encoded width))
    (cursor : Word width) (stack : State width) (hw : 18<2^width)
    (hc : ∀ current∈WordHashExpressionArrayExec.prefixes input packet code budget cursor (view stack),current.length≤17) :
    view (run input packet code budget cursor stack)=WordHashExpressionArrayExec.run input packet code budget cursor (view stack) ∧
    (prefixes input packet code budget cursor stack).map view=
      WordHashExpressionArrayExec.prefixes input packet code budget cursor (view stack) := by
  induction budget generalizing cursor stack with
  | zero => exact ⟨rfl,rfl⟩
  | succ budget ih =>
    cases hr : code[cursor.val]? with
    | none => simp only [run,prefixes,WordHashExpressionArrayExec.run,WordHashExpressionArrayExec.prefixes,hr];exact ⟨True.intro,rfl⟩
    | some instruction =>
      rw [WordHashExpressionArrayExec.prefixes,hr] at hc
      have hn : (WordHashExpressionEncoding.step input packet instruction (view stack)).length≤17 :=
        hc _ (List.mem_cons_of_mem _ (initial_mem width budget input packet code (word width (cursor.val+1)) _))
      have hs := WordHashFixedStackStep.refinement width input packet instruction stack hw hn
      have ht := ih (word width (cursor.val+1)) (WordHashFixedStackStep.step input packet instruction stack) (by
        intro current hm
        rw [hs] at hm
        exact hc current (List.mem_cons_of_mem _ hm))
      rw [hs] at ht
      rw [run,prefixes,WordHashExpressionArrayExec.run,WordHashExpressionArrayExec.prefixes]
      simp only [hr,List.map_cons]
      exact ⟨ht.1,congrArg (fun tail => view stack::tail) ht.2⟩

def evaluate (width : Nat) (input : Input width) (packet : Packet width) (expression : Expr) : Word width :=
  top (run input packet (program width expression) ((program width expression).size+1) (word width 0) (empty width))

theorem evaluate_result (width : Nat) (input : Input width) (packet : Packet width) (expression : Expr)
    (hw : 18<2^width) (he : expressionCost expression≤17) :
    evaluate width input packet expression=WordHashExpressionArrayExec.evaluate width input packet expression := by
  have hf : (program width expression).size+1<2^width := by
    have h := program_size_bound width expression;omega
  have h := (refinement width ((program width expression).size+1) input packet (program width expression)
    (word width 0) (empty width) hw (by
      intro current hm
      rw [empty_view] at hm
      exact Nat.le_trans (WordHashExpressionArrayExec.prefix_length width input packet expression (by omega) hf current hm) he)).1
  rw [empty_view] at h
  dsimp only [evaluate,WordHashExpressionArrayExec.evaluate]
  rw [top_view,h]

theorem fixed_slots_at_prefix (width budget : Nat) (input : Input width) (packet : Packet width) (code : Array (Encoded width))
    (cursor : Word width) (stack current : State width)
    (_hm : current∈prefixes input packet code budget cursor stack) : current.data.toArray.size+1=18 :=
  fixed_slots width current

end DynamicLexBFS.WordHashFixedStackArrayExec
