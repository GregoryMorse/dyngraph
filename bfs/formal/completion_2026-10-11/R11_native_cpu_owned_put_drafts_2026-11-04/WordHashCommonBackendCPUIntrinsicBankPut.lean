module
public import WordHashCommonBackendCPUPutCoreFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUIntrinsicBankPut
open WordHashLookupPacket (Word word Packet)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUBankEntry (Incoming)

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (incoming : Incoming dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUBankPutReturn.installedRun dataWidth base
    (WordHashCommonBackendCPUBankEntry.hashedRun dataWidth destination .value state incoming) hword

def charge (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (incoming : Incoming dataWidth state) : Nat :=
  WordHashCommonBackendCPUBankEntry.hashedCharge dataWidth destination .value state incoming+
    WordHashCommonBackendCPUBankPutReturn.installedCharge dataWidth base
      (WordHashCommonBackendCPUBankEntry.hashedRun dataWidth destination .value state incoming) hword

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUUnlinkLeaves.frame

theorem run_eq (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (incoming : Incoming dataWidth state) (input : Input dataWidth) (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) :
    run dataWidth base destination state hword incoming=WordHashCommonBackendCPUBankPut.run dataWidth base destination state hword input seen := by
  unfold run WordHashCommonBackendCPUBankPut.run
  rw [WordHashCommonBackendCPUBankEntry.hashed_eq dataWidth destination .value state incoming input seen]

theorem charge_eq (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (incoming : Incoming dataWidth state) (input : Input dataWidth) (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) :
    charge dataWidth base destination state hword incoming=WordHashCommonBackendCPUBankPut.charge dataWidth base destination state hword input seen := by
  unfold charge WordHashCommonBackendCPUBankPut.charge
  rw [WordHashCommonBackendCPUBankEntry.hashed_eq dataWidth destination .value state incoming input seen,
    WordHashCommonBackendCPUBankEntry.hashed_charge_eq dataWidth destination .value state incoming input seen]

theorem installed_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (value : Word dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (payload : WordHashCommonBackendCPUPayload.Payload dataWidth state.val value) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUBankPutReturn.installedRun dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following)
        (WordHashPhysicalBank.returned (WordHashPhysicalKernels.put base.val (WordHashPhysicalCaller.write (.argument .live) value reference))) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      WordHashCommonBackendCPUBankPutReturn.installedCharge dataWidth base state hword≤WordHashCommonBackendCPUBankPutReturn.installedBound base reference value := by
  obtain ⟨first,b,c,k,s,_⟩:=WordHashCommonBackendCPUPutMutationFrame.payload_correct_cost dataWidth state logical reference value bank core cache payload
  obtain ⟨second,sb,sc,sk,ss,_⟩:=WordHashCommonBackendCPUPutCoreFrame.correct_cost dataWidth base
    (WordHashCommonBackendCPUPayload.run dataWidth state) hword first _ b c k
  obtain ⟨following,fb,fc,fk,fs,_⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.caller .bankReturn)
    (WordHashCommonBackendCPUPutCore.run dataWidth base (WordHashCommonBackendCPUPayload.run dataWidth state) hword) second _ sb sc sk
  rw [WordHashCommonBackendCPUCoreCallback.caller_result] at fc
  have old:=WordHashCommonBackendCPUBankPutReturn.installed_correct_cost dataWidth base state hword logical reference value bank core cache payload
  exact ⟨following,fb,fc,fk,fs.trans (ss.trans s),old.choose_spec.2.2.2⟩

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key value : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) (incoming : Incoming dataWidth state)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical))
    (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val
      (WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0)))
    (payload : WordHashCommonBackendCPUPayload.Payload dataWidth state.val value) :
    ∃ following,Rep dataWidth (run dataWidth base destination state hword incoming).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalBank.put base.val limit frame destination scratch key value reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      charge dataWidth base destination state hword incoming≤WordHashCommonBackendCPUBankPut.bound base limit frame destination scratch key value reference := by
  let input:=WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0)
  have first:=WordHashCommonBackendCPUBankFront.hashed_correct_cost dataWidth destination .value state input seen logical reference bank core cache
  have hashedPayload : WordHashCommonBackendCPUPayload.Payload dataWidth (WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination .value state input seen).val value := by
    unfold WordHashCommonBackendCPUPayload.Payload
    rw [first.2.2.2.2.1]
    exact payload
  obtain ⟨following,b,c,k,s,cost⟩:=installed_correct_cost dataWidth base
    (WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination .value state input seen) hword
    (WordHashCommonBackendCPUBankFront.hashedAfter dataWidth destination .value state input seen logical)
    (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value reference)
    value first.1 first.2.1 first.2.2.1 hashedPayload
  have finalBank : Rep dataWidth (run dataWidth base destination state hword incoming).val.core.memory following := by
    rw [run_eq dataWidth base destination state hword incoming input seen]
    exact b
  refine ⟨following,finalBank,c,k,s.trans (WordHashCommonBackendCPUBankFrameLeaves.hashed_stable dataWidth destination .value state input seen logical),?_⟩
  rw [charge_eq dataWidth base destination state hword incoming input seen]
  exact Nat.add_le_add first.2.2.2.2.2 cost

end DynamicLexBFS.WordHashCommonBackendCPUIntrinsicBankPut
