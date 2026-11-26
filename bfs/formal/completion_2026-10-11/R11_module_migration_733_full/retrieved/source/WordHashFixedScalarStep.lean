module
public import WordHashFixedStackArrayExec

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashFixedScalarStep
open WordHashScalarLanguage WordHashLookupPacket WordHashScalarArrayStep

def test {width : Nat} (input : Input width) (packet : Packet width) : Test → Bool
  | .equal left right => decide ((WordHashFixedStackArrayExec.evaluate width input packet left).val=
      (WordHashFixedStackArrayExec.evaluate width input packet right).val)
  | .less left right => decide ((WordHashFixedStackArrayExec.evaluate width input packet left).val<
      (WordHashFixedStackArrayExec.evaluate width input packet right).val)

def exec {width : Nat} (input : Input width) : Code → Packet width → Packet width
  | .skip,packet => packet
  | .assign register expression,packet => put packet register (WordHashFixedStackArrayExec.evaluate width input packet expression)
  | .sequence first second,packet => exec input second (exec input first packet)
  | .branch condition yes no,packet => if test input packet condition then exec input yes packet else exec input no packet

theorem test_equivalent (width : Nat) (input : Input width) (packet : Packet width) (condition : Test)
    (hw : 18<2^width) (hc : testMaximum condition≤17) :
    test input packet condition=WordHashScalarArrayStep.test input packet condition := by
  cases condition with
  | equal left right | less left right =>
    have hl : expressionCost left≤17 := by
      have h := Nat.le_max_left (expressionCost left) (expressionCost right)
      dsimp only [testMaximum] at hc;omega
    have hr : expressionCost right≤17 := by
      have h := Nat.le_max_right (expressionCost left) (expressionCost right)
      dsimp only [testMaximum] at hc;omega
    simp only [test,WordHashScalarArrayStep.test,
      WordHashFixedStackArrayExec.evaluate_result width input packet left hw hl,
      WordHashFixedStackArrayExec.evaluate_result width input packet right hw hr]

theorem equivalent (width : Nat) (input : Input width) (code : Code) (packet : Packet width)
    (hw : 18<2^width) (hc : maximum code≤17) :
    exec input code packet=WordHashScalarArrayStep.exec input code packet := by
  induction code generalizing packet with
  | skip => rfl
  | assign register expression =>
    rw [exec,WordHashScalarArrayStep.exec,WordHashFixedStackArrayExec.evaluate_result width input packet expression hw hc]
  | sequence first second ihf ihs =>
    have hf : maximum first≤17 := by
      have h := Nat.le_max_left (maximum first) (maximum second)
      dsimp only [maximum] at hc;omega
    have hs : maximum second≤17 := by
      have h := Nat.le_max_right (maximum first) (maximum second)
      dsimp only [maximum] at hc;omega
    rw [exec,WordHashScalarArrayStep.exec,ihf packet hf,ihs _ hs]
  | branch condition yes no ihy ihn =>
    have ht : testMaximum condition≤17 := by
      have h := Nat.le_max_left (testMaximum condition) (max (maximum yes) (maximum no))
      dsimp only [maximum] at hc;omega
    have hy : maximum yes≤17 := by
      have h0 := Nat.le_max_left (maximum yes) (maximum no)
      have h1 := Nat.le_max_right (testMaximum condition) (max (maximum yes) (maximum no))
      dsimp only [maximum] at hc;omega
    have hn : maximum no≤17 := by
      have h0 := Nat.le_max_right (maximum yes) (maximum no)
      have h1 := Nat.le_max_right (testMaximum condition) (max (maximum yes) (maximum no))
      dsimp only [maximum] at hc;omega
    rw [exec,WordHashScalarArrayStep.exec,test_equivalent width input packet condition hw ht]
    split
    · exact ihy packet hy
    · exact ihn packet hn

theorem fixed_equivalent (width : Nat) (input : Input width) (packet : Packet width) (hw : 18<2^width) :
    exec input WordHashScalarStep.code packet=WordHashScalarArrayStep.exec input WordHashScalarStep.code packet :=
  equivalent width input _ packet hw (by rw [fixed_maximum];exact Nat.le_refl _)

end DynamicLexBFS.WordHashFixedScalarStep
