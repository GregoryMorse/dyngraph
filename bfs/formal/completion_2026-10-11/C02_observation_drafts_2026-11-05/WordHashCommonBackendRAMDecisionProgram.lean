module
public import WordHashCommonBackendRAMDecisionStages
public import WordHashCommonBackendCPUDecision

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMDecisionProgram
open WordHashLookupPacket (Word)
open WordHashCommonBackendRAMOutputMachine (State Registers data_width)
open WordHashCommonBackendRAMOutputProgram (run profile)
open WordHashCommonBackendOwnedDecision (Code)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUWordRead.run WordHashCommonBackendCPUWordRead.charge
  WordHashCommonBackendCPUOwnedArithmetic.run WordHashCommonBackendCPUOwnedArithmetic.charge
  WordHashCommonBackendCPUOwnedGuard.run WordHashCommonBackendCPUOwnedGuard.charge

def compile (dataWidth : Nat) : Code→WordHashCommonBackendRAMOutputProgram.Code dataWidth
  | .none => .stop false
  | .some source => WordHashCommonBackendRAMWordCapture.code dataWidth source .tag (.stop true)
  | .step op next => .cpu (WordHashCommonBackendCPUArithmeticCode.program dataWidth op) (compile dataWidth next)
  | .branch left right comparison yes no =>
    .cpu (WordHashCommonBackendRAMDecisionStages.guardCode dataWidth left right)
      (.branch comparison .y .z (compile dataWidth yes) (compile dataWidth no))

def Agreement (dataWidth : Nat) (actual : State dataWidth×Bool) (expected : Live dataWidth×Option (Word dataWidth)) : Prop :=
  actual.1.cpu=expected.1.val ∧
    match expected.2 with
    | none => actual.2=false
    | some value => actual.2=true ∧ WordHashFrameReadProgram.get actual.1.output.frame .tag=
        WordHashCommonWord.embed (data_width dataWidth) value

theorem profile_refines (dataWidth : Nat) (code : Code) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    Agreement dataWidth (profile (compile dataWidth code) ⟨state.val,registers⟩).1
      (WordHashCommonBackendCPUDecision.run dataWidth code state valid) ∧
    (profile (compile dataWidth code) ⟨state.val,registers⟩).2≤
      WordHashCommonBackendCPUDecision.charge dataWidth code state valid+5 := by
  induction code generalizing state registers with
  | none =>
    refine ⟨⟨rfl,rfl⟩,?_⟩
    change 1≤0+5
    decide
  | some source =>
    rw [compile,WordHashCommonBackendRAMWordCapture.step_profile dataWidth source .tag _ state valid registers]
    refine ⟨⟨rfl,rfl,?_⟩,?_⟩
    · simp only [profile,WordHashCommonBackendRAMWordCapture.reference,WordHashFrameReadProgram.get_put]
    · have scalar (spent : Nat) : spent+4+1≤spent+5 := by omega
      exact scalar (WordHashCommonBackendCPUWordRead.charge dataWidth source state)
  | step op next ih =>
    have tail:=ih (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth op state valid)
      (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth op state valid) registers
    rw [compile,WordHashCommonBackendRAMDecisionStages.arithmetic_profile]
    change Agreement dataWidth _ (WordHashCommonBackendCPUDecision.run dataWidth next
      (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth op state valid)
      (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth op state valid)) ∧ _
    refine ⟨tail.1,?_⟩
    change WordHashCommonBackendCPUOwnedArithmetic.charge dataWidth op state+_≤_
    exact Nat.add_le_add_left tail.2 _
  | branch left right comparison yes no ihy ihn =>
    have hy:=ihy (WordHashCommonBackendCPUOwnedGuard.run dataWidth left right comparison state).1
      (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth left right comparison state valid) registers
    have hn:=ihn (WordHashCommonBackendCPUOwnedGuard.run dataWidth left right comparison state).1
      (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth left right comparison state valid) registers
    rw [compile,WordHashCommonBackendRAMDecisionStages.guard_profile]
    cases selected : (WordHashCommonBackendCPUOwnedGuard.run dataWidth left right comparison state).2 with
    | true =>
      simp only [WordHashCommonBackendRAMDecisionStages.chooseProfile,WordHashCommonBackendCPUDecision.run,
        WordHashCommonBackendCPUDecision.charge,selected,ite_true]
      exact ⟨hy.1,Nat.add_le_add_left hy.2 _⟩
    | false =>
      simp only [WordHashCommonBackendRAMDecisionStages.chooseProfile,WordHashCommonBackendCPUDecision.run,
        WordHashCommonBackendCPUDecision.charge,selected,Bool.false_eq_true,ite_false]
      exact ⟨hn.1,Nat.add_le_add_left hn.2 _⟩

theorem run_refines (dataWidth : Nat) (code : Code) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    Agreement dataWidth (run (compile dataWidth code) ⟨state.val,registers⟩)
      (WordHashCommonBackendCPUDecision.run dataWidth code state valid) := by
  have actual:=(profile_refines dataWidth code state valid registers).1
  rw [WordHashCommonBackendRAMOutputProgram.erasure] at actual
  exact actual

theorem cost_bound (dataWidth : Nat) (code : Code) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    (profile (compile dataWidth code) ⟨state.val,registers⟩).2≤WordHashCommonBackendCPUDecision.bound code+5 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have old:=WordHashCommonBackendCPUDecision.correct_cost dataWidth code state
    ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned
  exact Nat.le_trans (profile_refines dataWidth code state _ registers).2 (Nat.add_le_add_right old.2.2 5)

theorem correct_cost (dataWidth : Nat) (code : Code) (state : Live dataWidth)
    (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    Agreement dataWidth (run (compile dataWidth code) ⟨state.val,registers⟩)
      (WordHashCommonBackendCPUDecision.run dataWidth code state valid) ∧
    (profile (compile dataWidth code) ⟨state.val,registers⟩).2≤WordHashCommonBackendCPUDecision.bound code+5 := by
  exact ⟨run_refines dataWidth code state valid registers,cost_bound dataWidth code state valid registers⟩

end DynamicLexBFS.WordHashCommonBackendRAMDecisionProgram
