module
public import WordHashExpressionArrayExec
public import WordHashScalarStep

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashScalarArrayStep
open WordHashScalarLanguage WordHashLookupPacket

def testMaximum : Test → Nat
  | .equal left right | .less left right => max (expressionCost left) (expressionCost right)

def maximum : Code → Nat
  | .skip => 0
  | .assign _ expression => expressionCost expression
  | .sequence first second => max (maximum first) (maximum second)
  | .branch condition yes no => max (testMaximum condition) (max (maximum yes) (maximum no))

def test {width : Nat} (input : Input width) (state : Packet width) : Test → Bool
  | .equal left right => decide ((WordHashExpressionArrayExec.evaluate width input state left).val=
      (WordHashExpressionArrayExec.evaluate width input state right).val)
  | .less left right => decide ((WordHashExpressionArrayExec.evaluate width input state left).val<
      (WordHashExpressionArrayExec.evaluate width input state right).val)

def exec {width : Nat} (input : Input width) : Code → Packet width → Packet width
  | .skip,state => state
  | .assign register expression,state => put state register (WordHashExpressionArrayExec.evaluate width input state expression)
  | .sequence first second,state => exec input second (exec input first state)
  | .branch condition yes no,state => if test input state condition then exec input yes state else exec input no state

theorem expression_fit (width : Nat) (expression : Expr) (hc : expressionCost expression+1<2^width) :
    (WordHashExpressionEncoding.program width expression).size+1<2^width := by
  have h := WordHashExpressionEncoding.program_size_bound width expression
  omega

theorem test_equivalent (width : Nat) (input : Input width) (state : Packet width) (condition : Test)
    (hw : 10<2^width) (hc : testMaximum condition+1<2^width) :
    test input state condition=WordHashScalarLanguage.test input state condition := by
  cases condition with
  | equal left right | less left right =>
    have hl : expressionCost left+1<2^width := by
      have h := Nat.le_max_left (expressionCost left) (expressionCost right)
      dsimp only [testMaximum] at hc;omega
    have hr : expressionCost right+1<2^width := by
      have h := Nat.le_max_right (expressionCost left) (expressionCost right)
      dsimp only [testMaximum] at hc;omega
    simp only [test,WordHashScalarLanguage.test,
      WordHashExpressionArrayExec.evaluate_result width input state left hw (expression_fit width left hl),
      WordHashExpressionArrayExec.evaluate_result width input state right hw (expression_fit width right hr)]

theorem equivalent (width : Nat) (input : Input width) (code : Code) (state : Packet width)
    (hw : 10<2^width) (hc : maximum code+1<2^width) :
    exec input code state=WordHashScalarLanguage.exec input code state := by
  induction code generalizing state with
  | skip => rfl
  | assign register expression =>
    rw [exec,WordHashScalarLanguage.exec,
      WordHashExpressionArrayExec.evaluate_result width input state expression hw (expression_fit width expression hc)]
  | sequence first second ihf ihs =>
    have hf : maximum first+1<2^width := by
      have h := Nat.le_max_left (maximum first) (maximum second)
      dsimp only [maximum] at hc;omega
    have hs : maximum second+1<2^width := by
      have h := Nat.le_max_right (maximum first) (maximum second)
      dsimp only [maximum] at hc;omega
    rw [exec,WordHashScalarLanguage.exec,ihf state hf,ihs _ hs]
  | branch condition yes no ihy ihn =>
    have ht : testMaximum condition+1<2^width := by
      have h := Nat.le_max_left (testMaximum condition) (max (maximum yes) (maximum no))
      dsimp only [maximum] at hc;omega
    have hy : maximum yes+1<2^width := by
      have h0 := Nat.le_max_left (maximum yes) (maximum no)
      have h1 := Nat.le_max_right (testMaximum condition) (max (maximum yes) (maximum no))
      dsimp only [maximum] at hc;omega
    have hn : maximum no+1<2^width := by
      have h0 := Nat.le_max_right (maximum yes) (maximum no)
      have h1 := Nat.le_max_right (testMaximum condition) (max (maximum yes) (maximum no))
      dsimp only [maximum] at hc;omega
    rw [exec,WordHashScalarLanguage.exec,test_equivalent width input state condition hw ht]
    split
    · exact ihy state hy
    · exact ihn state hn

def testCharge (width : Nat) : Test → Nat
  | .equal left right | .less left right =>
      (WordHashExpressionEncoding.program width left).size+(WordHashExpressionEncoding.program width right).size+3

def charge {width : Nat} (input : Input width) : Code → Packet width → Nat
  | .skip,_ => 1
  | .assign _ expression,_ => (WordHashExpressionEncoding.program width expression).size+2
  | .sequence first second,state => charge input first state+charge input second (exec input first state)+1
  | .branch condition yes no,state => testCharge width condition+if test input state condition then charge input yes state else charge input no state

theorem test_charge_bound (width : Nat) (condition : Test) : testCharge width condition≤testCost condition := by
  cases condition with
  | equal left right | less left right =>
    exact Nat.add_le_add_right (Nat.add_le_add (WordHashExpressionEncoding.program_size_bound width left)
      (WordHashExpressionEncoding.program_size_bound width right)) 3

theorem charge_bound (width : Nat) (input : Input width) (code : Code) (state : Packet width)
    (hw : 10<2^width) (hc : maximum code+1<2^width) :
    charge input code state≤WordHashScalarLanguage.cost input code state := by
  induction code generalizing state with
  | skip => exact Nat.le_refl _
  | assign register expression => exact Nat.add_le_add_right (WordHashExpressionEncoding.program_size_bound width expression) 2
  | sequence first second ihf ihs =>
    have hf : maximum first+1<2^width := by
      have h := Nat.le_max_left (maximum first) (maximum second)
      dsimp only [maximum] at hc;omega
    have hs : maximum second+1<2^width := by
      have h := Nat.le_max_right (maximum first) (maximum second)
      dsimp only [maximum] at hc;omega
    simp only [charge,WordHashScalarLanguage.cost,equivalent width input first state hw hf]
    exact Nat.add_le_add_right (Nat.add_le_add (ihf state hf) (ihs _ hs)) 1
  | branch condition yes no ihy ihn =>
    have ht : testMaximum condition+1<2^width := by
      have h := Nat.le_max_left (testMaximum condition) (max (maximum yes) (maximum no))
      dsimp only [maximum] at hc;omega
    have hy : maximum yes+1<2^width := by
      have h0 := Nat.le_max_left (maximum yes) (maximum no)
      have h1 := Nat.le_max_right (testMaximum condition) (max (maximum yes) (maximum no))
      dsimp only [maximum] at hc;omega
    have hn : maximum no+1<2^width := by
      have h0 := Nat.le_max_right (maximum yes) (maximum no)
      have h1 := Nat.le_max_right (testMaximum condition) (max (maximum yes) (maximum no))
      dsimp only [maximum] at hc;omega
    simp only [charge,WordHashScalarLanguage.cost,test_equivalent width input state condition hw ht]
    split
    · exact Nat.add_le_add (test_charge_bound width condition) (ihy state hy)
    · exact Nat.add_le_add (test_charge_bound width condition) (ihn state hn)

theorem fixed_maximum : maximum WordHashScalarStep.code=17 := by decide

theorem fixed_equivalent (width : Nat) (input : Input width) (state : Packet width) (hw : 18<2^width) :
    exec input WordHashScalarStep.code state=WordHashScalarLanguage.exec input WordHashScalarStep.code state :=
  equivalent width input _ state (by omega) (by rw [fixed_maximum];omega)

end DynamicLexBFS.WordHashScalarArrayStep
