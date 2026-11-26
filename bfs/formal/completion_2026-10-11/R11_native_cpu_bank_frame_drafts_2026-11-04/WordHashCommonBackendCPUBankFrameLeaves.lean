module
public import WordHashCommonBackendCPUContextCounters

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBankFrameLeaves
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCallerIngress (Input Instruction)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem ingress_stable (dataWidth : Nat) (steps : List Instruction) (logical : State dataWidth) :
    Stable dataWidth logical (WordHashCommonBackendCPUIngress.after dataWidth steps logical) := by
  unfold Stable WordHashCommonBackendCPUUnlinkLeaves.frame
  refine Prod.ext ?_ ?_
  · rfl
  · refine Prod.ext ?_ ?_
    · rfl
    · refine Prod.ext ?_ ?_
      · rfl
      · exact Prod.ext (WordHashCommonBackendCPUIngress.after_observations dataWidth steps logical).1 rfl

theorem hash_stable (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (logical : State dataWidth) :
    Stable dataWidth logical (WordHashCommonBackendCPUHashRuntime.after dataWidth reg logical) := rfl

attribute [local irreducible] WordHashCommonBackendCPUUnlinkLeaves.frame

theorem front_stable (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (input : Input dataWidth)
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) (logical : State dataWidth) :
    Stable dataWidth logical (WordHashCommonBackendCPUBankFront.after dataWidth destination state input incoming logical) := by
  unfold WordHashCommonBackendCPUBankFront.after
  exact (WordHashCommonBackendCPUFrameLeaves.callback_stable _ _ _ _).trans
    ((WordHashCommonBackendCPUFrameLeaves.callback_stable _ _ _ _).trans (ingress_stable _ _ _))

theorem hashed_stable (dataWidth : Nat) (destination : Bool) (reg : WordHashScalarLanguage.Reg)
    (state : Live dataWidth) (input : Input dataWidth)
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) (logical : State dataWidth) :
    Stable dataWidth logical (WordHashCommonBackendCPUBankFront.hashedAfter dataWidth destination reg state input incoming logical) :=
  (hash_stable _ _ _).trans (front_stable dataWidth destination state input incoming logical)

end DynamicLexBFS.WordHashCommonBackendCPUBankFrameLeaves
