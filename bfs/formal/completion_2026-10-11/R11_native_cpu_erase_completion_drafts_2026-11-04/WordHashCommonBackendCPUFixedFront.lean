module
public import WordHashCommonBackendCPUOwnedProtectedUnlink
public import WordHashCommonBackendOwnedFixed

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFixedFront
open WordHashCommonBackendOwnedFixed (Operation)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUBankEntry (Incoming)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)

def run (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (incoming : Incoming dataWidth state) : Live dataWidth :=
  match operation with
  | .plant _ _ _ => WordHashCommonBackendCPUBankEntry.hashedRun dataWidth destination .fuel state incoming
  | .close => WordHashCommonBackendCPUBankEntry.frontRun dataWidth destination state incoming

def charge (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (incoming : Incoming dataWidth state) : Nat :=
  match operation with
  | .plant _ _ _ => WordHashCommonBackendCPUBankEntry.hashedCharge dataWidth destination .fuel state incoming
  | .close => WordHashCommonBackendCPUBankEntry.frontCharge dataWidth destination state incoming

def expected {dataWidth : Nat} (destination : Bool) (operation : Operation) (input : Input dataWidth) (reference : WordHashPhysicalStack.State dataWidth) : WordHashPhysicalStack.State dataWidth :=
  match operation with
  | .plant _ _ _ => WordHashPhysicalABI.hash .fuel (WordHashCommonBackendBankFront.expected destination false input reference)
  | .close => WordHashCommonBackendBankFront.expected destination false input reference

def bound (operation : Operation) : Nat :=
  match operation with
  | .plant _ _ _ => WordHashCommonBackendCPUBankFront.hashedBound
  | .close => WordHashCommonBackendCPUBankFront.frontBound

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUUnlinkLeaves.frame

theorem correct_cost (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : Live dataWidth) (incoming : Incoming dataWidth state)
    (input : Input dataWidth) (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (run dataWidth destination operation state incoming).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (expected destination operation input reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧ charge dataWidth destination operation state incoming≤bound operation := by
  cases operation with
  | plant location key value =>
    have actual:=WordHashCommonBackendCPUBankFront.hashed_correct_cost dataWidth destination .fuel state input seen logical reference bank core cache
    rw [←WordHashCommonBackendCPUBankEntry.hashed_eq dataWidth destination .fuel state incoming input seen,
      ←WordHashCommonBackendCPUBankEntry.hashed_charge_eq dataWidth destination .fuel state incoming input seen] at actual
    exact ⟨WordHashCommonBackendCPUBankFront.hashedAfter dataWidth destination .fuel state input seen logical,
      actual.1,actual.2.1,actual.2.2.1,WordHashCommonBackendCPUBankFrameLeaves.hashed_stable _ _ _ _ _ _ _,actual.2.2.2.2.2⟩
  | close =>
    have actual:=WordHashCommonBackendCPUBankFront.correct_cost dataWidth destination state input seen logical reference bank core cache
    rw [←WordHashCommonBackendCPUBankEntry.front_eq dataWidth destination state incoming input seen,
      ←WordHashCommonBackendCPUBankEntry.front_charge_eq dataWidth destination state incoming input seen] at actual
    exact ⟨WordHashCommonBackendCPUBankFront.after dataWidth destination state input seen logical,
      actual.1,actual.2.1,actual.2.2.1,WordHashCommonBackendCPUBankFrameLeaves.front_stable _ _ _ _ _ _,actual.2.2.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUFixedFront
