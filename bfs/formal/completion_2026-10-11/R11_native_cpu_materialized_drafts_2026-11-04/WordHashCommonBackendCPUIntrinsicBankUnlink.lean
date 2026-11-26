module
public import WordHashCommonBackendCPUBankEntry

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUIntrinsicBankUnlink
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUBankEntry (Incoming)

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (incoming : Incoming dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .bankReturn)
    (WordHashCommonBackendCPUUnlinkChain.run dataWidth base
      (WordHashCommonBackendCPUBankEntry.hashedRun dataWidth destination .value state incoming) hword)

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (incoming : Incoming dataWidth state) : Live dataWidth × Nat :=
  let hashed:=WordHashCommonBackendCPUBankEntry.hashedRun dataWidth destination .value state incoming
  let unlinked:=WordHashCommonBackendCPUUnlinkChain.run dataWidth base hashed hword
  (run dataWidth base destination state hword incoming,
    WordHashCommonBackendCPUBankEntry.hashedCharge dataWidth destination .value state incoming+
    (WordHashCommonBackendCPUUnlinkChain.profile dataWidth base hashed hword).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.caller .bankReturn))) unlinked.val).2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem run_eq (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (incoming : Incoming dataWidth state) (input : Input dataWidth) (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) :
    run dataWidth base destination state hword incoming=WordHashCommonBackendCPUBankUnlink.run dataWidth base destination state hword input seen := by
  unfold run WordHashCommonBackendCPUBankUnlink.run
  rw [WordHashCommonBackendCPUBankEntry.hashed_eq dataWidth destination .value state incoming input seen]

theorem profile_eq (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (incoming : Incoming dataWidth state) (input : Input dataWidth) (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) :
    profile dataWidth base destination state hword incoming=WordHashCommonBackendCPUBankUnlink.profile dataWidth base destination state hword input seen := by
  unfold profile WordHashCommonBackendCPUBankUnlink.profile
  rw [run_eq dataWidth base destination state hword incoming input seen,
    WordHashCommonBackendCPUBankEntry.hashed_eq dataWidth destination .value state incoming input seen,
    WordHashCommonBackendCPUBankEntry.hashed_charge_eq dataWidth destination .value state incoming input seen]

end DynamicLexBFS.WordHashCommonBackendCPUIntrinsicBankUnlink
