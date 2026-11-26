module
public import WordHashCommonBackendCPUBankFront

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBankPut
open WordHashLookupPacket (Word word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) : Live dataWidth :=
  WordHashCommonBackendCPUBankPutReturn.installedRun dataWidth base
    (WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination .value state input incoming) hword

def charge (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) : Nat :=
  WordHashCommonBackendCPUBankFront.hashedCharge dataWidth destination .value state input incoming+
    WordHashCommonBackendCPUBankPutReturn.installedCharge dataWidth base
      (WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination .value state input incoming) hword

def bound {dataWidth : Nat} (base limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key value : Word dataWidth) (reference : WordHashPhysicalStack.State dataWidth) : Nat :=
  WordHashCommonBackendCPUBankFront.hashedBound+WordHashCommonBackendCPUBankPutReturn.installedBound base
    (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value reference) value

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key value : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical))
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val
      (WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0)))
    (payload : WordHashCommonBackendCPUPayload.Payload dataWidth state.val value) :
    let input:=WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0)
    ∃ following, Rep dataWidth (run dataWidth base destination state hword input incoming).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalBank.put base.val limit frame destination scratch key value reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ charge dataWidth base destination state hword input incoming≤bound base limit frame destination scratch key value reference := by
  dsimp only
  unfold run charge
  generalize hashed_eq : WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination .value state _ incoming = hashed
  have first:=WordHashCommonBackendCPUBankFront.hashed_correct_cost dataWidth destination .value state _ incoming logical reference bank core cache
  rw [hashed_eq] at first
  let view:=WordHashCommonBackendCPUBankFront.hashedAfter dataWidth destination .value state _ incoming logical
  have hashedPayload : WordHashCommonBackendCPUPayload.Payload dataWidth hashed.val value := by
    unfold WordHashCommonBackendCPUPayload.Payload
    rw [first.2.2.2.2.1]
    exact payload
  have actual:=WordHashCommonBackendCPUBankPutReturn.installed_correct_cost dataWidth base hashed hword view
    (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value reference)
    value first.1 first.2.1 first.2.2.1 hashedPayload
  obtain ⟨following,finalBank,finalCore,finalCache,finalBound⟩:=actual
  exact ⟨following,finalBank,finalCore,finalCache,Nat.add_le_add first.2.2.2.2.2 finalBound⟩

theorem stored_reference (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key value : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical))
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val
      (WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0)))
    (payload : WordHashCommonBackendCPUPayload.Payload dataWidth state.val value) :
    let input:=WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0)
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base destination state hword input incoming).val.core.memory
      (WordHashPhysicalBank.put base.val limit frame destination scratch key value reference) := by
  obtain ⟨following,finalBank,finalCore,_,_⟩:=correct_cost dataWidth base limit frame destination scratch key value state hword logical reference bank core cache incoming payload
  exact WordHashCommonBackendCPUStoredCore.transport dataWidth _ following finalBank _ finalCore

end DynamicLexBFS.WordHashCommonBackendCPUBankPut
