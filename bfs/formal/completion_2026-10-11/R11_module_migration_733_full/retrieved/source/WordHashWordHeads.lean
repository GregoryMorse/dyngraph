module
public import WordHashWordFields

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordHeads
open WordHashLookupPacket WordHashWordProgram WordHashWordFields

theorem sequence_state {width : Nat} (context : Context width) (first second : Code) (state : Machine width) :
    (run context (.sequence first second) state).1=(run context second (run context first state).1).1 :=rfl

theorem assign_state {width : Nat} (context : Context width) (reg : WordHashScalarLanguage.Reg) (expression : Expr) (state : Machine width) :
    (run context (.assign reg expression) state).1={state with packet:=WordHashScalarLanguage.put state.packet reg (evaluate context state expression).1} :=rfl

theorem branch_state {width : Nat} (context : Context width) (condition : Test) (yes no : Code) (state : Machine width) :
    (run context (.branch condition yes no) state).1=
      if (test context state condition).1 then (run context yes state).1 else (run context no state).1 := by
  cases ht : (test context state condition).1 <;> simp only [run,ht,Bool.false_eq_true,ite_false,ite_true]

def markedCode : Code :=
  .sequence (.assign .cursor (.register .query))
  (.sequence (readCode .directory)
  (.sequence (.assign .key (.register .answer))
  (.sequence (.assign .query (.register .answer))
  (.sequence (readCode .owners)
  (.sequence (.assign .query (.register .cursor))
    (.branch (.less (.register .key) (.metadata .initialized))
      (.branch (.equal (.register .answer) (.register .cursor)) (.assign .answerTag (.literal 1)) (.assign .answerTag (.literal 0)))
      (.assign .answerTag (.literal 0))))))))

def markedResult {width : Nat} (start cap : Nat) (initialized : Word width) (state : Machine width) : Machine width :=
  let key:=state.packet.query
  let directory:=WordHashHeapFields.read state.memory start cap .directory key.val
  let owner:=WordHashHeapFields.read state.memory start cap .owners directory.val
  let flag:=if WordHashHeapHeads.Marked state.memory start cap initialized key then word width 1 else word width 0
  {state with packet:={state.packet with cursor:=key,key:=directory,query:=key,answer:=owner,answerTag:=flag}}

theorem marked_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 5<2^width) :
    (run (environment width start cap initialized live) markedCode state).1=markedResult start cap initialized state := by
  have reads :=fun (machine : Machine width) (field : WordHashHeapFields.Field)=>
    WordHashWordFields.read_refinement start cap initialized live machine field hf hw
  simp only [markedCode,sequence_state,assign_state,reads,branch_state,evaluate,test,contextGet,
    WordHashScalarLanguage.get,WordHashScalarLanguage.put,markedResult,WordHashHeapHeads.Marked]
  simp only [environment]
  by_cases hi : (WordHashHeapFields.read state.memory start cap .directory state.packet.query.val).val<initialized.val
  · by_cases he : WordHashHeapFields.read state.memory start cap .owners
        (WordHashHeapFields.read state.memory start cap .directory state.packet.query.val).val=state.packet.query
    · simp only [hi,he,decide_true,ite_true,and_self]
    · have hv : (WordHashHeapFields.read state.memory start cap .owners
          (WordHashHeapFields.read state.memory start cap .directory state.packet.query.val).val).val≠state.packet.query.val :=
        fun h=>he (Fin.ext h)
      simp only [hi,he,hv,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,and_false]
  · simp only [hi,decide_false,Bool.false_eq_true,ite_false,false_and]

def readHeadCode : Code :=
  .sequence markedCode (.branch (.equal (.register .answerTag) (.literal 1)) (readCode .values) (.assign .answer (.literal 0)))

theorem head_read_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 5<2^width) :
    (run (environment width start cap initialized live) readHeadCode state).1.packet.answer=
      WordHashHeapHeads.readHead state.memory start cap initialized state.packet.query ∧
      (run (environment width start cap initialized live) readHeadCode state).1.memory=state.memory := by
  have hzero:=word_value width 0 (Nat.two_pow_pos width)
  have hone:=word_value width 1 (by omega)
  have reads :=fun (machine : Machine width) (field : WordHashHeapFields.Field)=>
    WordHashWordFields.read_refinement start cap initialized live machine field hf hw
  simp only [readHeadCode,sequence_state,marked_refinement start cap initialized live state hf hw,branch_state,
    markedResult,test,evaluate,WordHashScalarLanguage.get]
  by_cases hm : WordHashHeapHeads.Marked state.memory start cap initialized state.packet.query
  · simp only [ite_eq_left hm,hone,decide_true,ite_true,reads,WordHashHeapHeads.readHead]
    exact ⟨True.intro,True.intro⟩
  · have hne : (0:Nat)≠1 :=by decide
    simp only [ite_eq_right hm,hzero,hone,hne,decide_false,Bool.false_eq_true,ite_false,
      assign_state,evaluate,WordHashScalarLanguage.put,WordHashHeapHeads.readHead]
    exact ⟨True.intro,True.intro⟩

theorem marked_work {width : Nat} (context : Context width) (state : Machine width) :
    (run context markedCode state).2≤48 :=
  Nat.le_trans (work_bound context markedCode state) (by decide)

theorem head_read_work {width : Nat} (context : Context width) (state : Machine width) :
    (run context readHeadCode state).2≤64 :=
  Nat.le_trans (work_bound context readHeadCode state) (by decide)

end DynamicLexBFS.WordHashWordHeads
