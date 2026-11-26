module
public import WordHashWordRecordStore

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordPacketStep
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashWordHeads

def setControl (value : Nat) : Code := .assign .control (.literal value)
def isZero (reg : WordHashScalarLanguage.Reg) : Test := .equal (.register reg) (.literal 0)
def fuelCode : Code := .branch (isZero .fuel) (setControl 6) (setControl 1)
def nullCode : Code := .branch (isZero .cursor) (setControl 6) (setControl 2)
def compareCode : Code := .branch (isZero .nodeTag) (setControl 6)
  (.branch (.equal (.register .key) (.register .query)) (setControl 4) (setControl 5))
def valueCode : Code := .branch (isZero .nodeTag)
  (.sequence (setControl 6) (.assign .answerTag (.literal 0)))
  (.sequence (setControl 6)
    (.sequence (.assign .answerTag (.literal 1)) (.assign .answer (.register .value))))
def nextCode : Code := .branch (isZero .nodeTag) (setControl 6)
  (.sequence (setControl 0)
    (.sequence (.assign .fuel (.subtract (.register .fuel) (.literal 1)))
      (.sequence (.assign .cursor (.register .next)) (.assign .nodeTag (.literal 0)))))
def code : Code :=
  .branch (.equal (.register .control) (.literal 0)) fuelCode
    (.branch (.equal (.register .control) (.literal 1)) nullCode
      (.branch (.equal (.register .control) (.literal 2)) WordHashWordRecordLoad.loadCode
        (.branch (.equal (.register .control) (.literal 3)) compareCode
          (.branch (.equal (.register .control) (.literal 4)) valueCode
            (.branch (.equal (.register .control) (.literal 5)) nextCode .skip)))))

theorem dispatch {width : Nat} (context : Context width) (state : Machine width) (hw : 7<2^width) :
    (run context code state).1=
      match pc state.packet.pc.val with
      | .fuel => (run context fuelCode state).1
      | .null => (run context nullCode state).1
      | .load => (run context WordHashWordRecordLoad.loadCode state).1
      | .compare => (run context compareCode state).1
      | .value => (run context valueCode state).1
      | .next => (run context nextCode state).1
      | .done => state := by
  have hc : ∀ value,value≤6 → (word width value).val=value := by intro value hb;apply word_value;omega
  simp only [code,branch_state,test,evaluate,WordHashScalarLanguage.get,
    hc 0 (by omega),hc 1 (by omega),hc 2 (by omega),hc 3 (by omega),hc 4 (by omega),hc 5 (by omega),
    decide_eq_true_eq,pc]
  by_cases h0 : state.packet.pc.val=0
  · simp only [h0,ite_true]
  · simp only [h0,ite_false]
    by_cases h1 : state.packet.pc.val=1
    · simp only [h1,ite_true]
    · simp only [h1,ite_false]
      by_cases h2 : state.packet.pc.val=2
      · simp only [h2,ite_true]
      · simp only [h2,ite_false]
        by_cases h3 : state.packet.pc.val=3
        · simp only [h3,ite_true]
        · simp only [h3,ite_false]
          by_cases h4 : state.packet.pc.val=4
          · simp only [h4,ite_true]
          · simp only [h4,ite_false]
            by_cases h5 : state.packet.pc.val=5
            · simp only [h5,ite_true]
            · simp only [h5,ite_false,run]

theorem step_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (run (environment width start cap initialized live) code state).1=
      {state with packet:=(WordHashLookupPacketExec.step
        (WordHashHeapBank.load state.memory start cap live) state.packet)} := by
  have hc : ∀ value,value≤6 → (word width value).val=value := by intro value hb;apply word_value;omega
  rw [dispatch _ state hw]
  cases hp : pc state.packet.pc.val <;> simp only [WordHashLookupPacketExec.step,hp]
  case load =>
    rw [WordHashWordRecordLoad.load_refinement start cap initialized live state hf hw]
    unfold WordHashWordRecordLoad.expected
    cases WordHashHeapBank.load state.memory start cap live state.packet.cursor <;> rfl
  case compare =>
    simp only [compareCode,isZero,setControl,run,test,evaluate,WordHashScalarLanguage.get,
      WordHashScalarLanguage.put,hc 0 (by omega),decide_eq_true_eq]
    by_cases ht : state.packet.nodeTag.val=0 <;> by_cases hk : state.packet.key.val=state.packet.query.val
    all_goals simp only [ht,hk,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false]
  all_goals
    simp only [fuelCode,nullCode,valueCode,nextCode,isZero,setControl,run,test,evaluate,
      WordHashScalarLanguage.get,WordHashScalarLanguage.put,hc 0 (by omega),hc 1 (by omega),decide_eq_true_eq]
    split <;> first | rfl | (split <;> rfl)

theorem step_work {width : Nat} (context : Context width) (state : Machine width) :
    (run context code state).2≤128 := Nat.le_trans (work_bound context code state) (by decide)

end DynamicLexBFS.WordHashWordPacketStep
