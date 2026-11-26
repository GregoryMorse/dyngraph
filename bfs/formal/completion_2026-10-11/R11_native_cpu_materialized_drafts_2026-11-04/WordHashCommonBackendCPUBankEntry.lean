module
public import WordHashCommonBackendCPUBankUnlinkFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBankEntry
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPULookupRound (Live)

def Incoming (dataWidth : Nat) (state : Live dataWidth) : Prop :=
  ∃ input,WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input

theorem ingress_ready (dataWidth : Nat) (state : Live dataWidth) (incoming : Incoming dataWidth state) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth
      (WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUIngress.program dataWidth WordHashCallerIngress.program) state.val) := by
  obtain ⟨input,seen⟩:=incoming
  exact WordHashCommonBackendCPUIngress.ready_state dataWidth WordHashCallerIngress.program state input seen

def ingressRun (dataWidth : Nat) (state : Live dataWidth) (incoming : Incoming dataWidth state) : Live dataWidth :=
  ⟨WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUIngress.program dataWidth WordHashCallerIngress.program) state.val,
    ingress_ready dataWidth state incoming⟩

def frontRun (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (incoming : Incoming dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.setup destination)
    (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .argument) (ingressRun dataWidth state incoming))

def frontCharge (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (incoming : Incoming dataWidth state) : Nat :=
  let entered:=ingressRun dataWidth state incoming
  let loaded:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .argument) entered
  WordHashCommonBackendCPUIngress.charge dataWidth WordHashCallerIngress.program state+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.caller .argument))) entered.val).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.setup destination))) loaded.val).2

def hashedRun (dataWidth : Nat) (destination : Bool) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth) (incoming : Incoming dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUHashRuntime.run dataWidth reg (frontRun dataWidth destination state incoming)

def hashedCharge (dataWidth : Nat) (destination : Bool) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth) (incoming : Incoming dataWidth state) : Nat :=
  frontCharge dataWidth destination state incoming+WordHashCommonBackendCPUHashRuntime.charge dataWidth reg (frontRun dataWidth destination state incoming)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem ingress_eq (dataWidth : Nat) (state : Live dataWidth) (incoming : Incoming dataWidth state) (input : Input dataWidth)
    (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) :
    ingressRun dataWidth state incoming=WordHashCommonBackendCPUIngress.run dataWidth WordHashCallerIngress.program state input seen := rfl

theorem front_eq (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (incoming : Incoming dataWidth state) (input : Input dataWidth)
    (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) :
    frontRun dataWidth destination state incoming=WordHashCommonBackendCPUBankFront.run dataWidth destination state input seen := by
  unfold frontRun WordHashCommonBackendCPUBankFront.run
  rw [ingress_eq dataWidth state incoming input seen]

theorem front_charge_eq (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (incoming : Incoming dataWidth state) (input : Input dataWidth)
    (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) :
    frontCharge dataWidth destination state incoming=WordHashCommonBackendCPUBankFront.charge dataWidth destination state input seen := by
  unfold frontCharge WordHashCommonBackendCPUBankFront.charge
  rw [ingress_eq dataWidth state incoming input seen]

theorem hashed_eq (dataWidth : Nat) (destination : Bool) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth)
    (incoming : Incoming dataWidth state) (input : Input dataWidth) (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) :
    hashedRun dataWidth destination reg state incoming=WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination reg state input seen := by
  unfold hashedRun WordHashCommonBackendCPUBankFront.hashedRun
  rw [front_eq dataWidth destination state incoming input seen]

theorem hashed_charge_eq (dataWidth : Nat) (destination : Bool) (reg : WordHashScalarLanguage.Reg) (state : Live dataWidth)
    (incoming : Incoming dataWidth state) (input : Input dataWidth) (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) :
    hashedCharge dataWidth destination reg state incoming=WordHashCommonBackendCPUBankFront.hashedCharge dataWidth destination reg state input seen := by
  unfold hashedCharge WordHashCommonBackendCPUBankFront.hashedCharge
  rw [front_charge_eq dataWidth destination state incoming input seen,front_eq dataWidth destination state incoming input seen]

end DynamicLexBFS.WordHashCommonBackendCPUBankEntry
