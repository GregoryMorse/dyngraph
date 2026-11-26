module
public import WordHashCommonBackendCPUOwnedUnlink
public import WordHashCommonBackendOwnedRefresh

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPURefreshFront
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUBankEntry (Incoming)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)

def run (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (incoming : Incoming dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.refresh destination)
    (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .portsLoad) (WordHashCommonBackendCPUBankEntry.ingressRun dataWidth state incoming))

def charge (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (incoming : Incoming dataWidth state) : Nat :=
  let entered:=WordHashCommonBackendCPUBankEntry.ingressRun dataWidth state incoming
  let loaded:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .portsLoad) entered
  WordHashCommonBackendCPUIngress.charge dataWidth WordHashCallerIngress.program state+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.caller .portsLoad))) entered.val).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.refresh destination))) loaded.val).2

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUUnlinkLeaves.frame

theorem correct_cost (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) (incoming : Incoming dataWidth state)
    (input : Input dataWidth) (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (run dataWidth destination state incoming).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashCommonBackendBankFront.expected destination true input reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      charge dataWidth destination state incoming≤2*WordHashCommonROMNativeCall.allowance+2243 := by
  have entered:=WordHashCommonBackendCPUIngress.correct_cost dataWidth WordHashCallerIngress.program state input seen logical reference bank core cache
  rw [←WordHashCommonBackendCPUBankEntry.ingress_eq dataWidth state incoming input seen] at entered
  let firstView:=WordHashCommonBackendCPUIngress.after dataWidth WordHashCallerIngress.program logical
  obtain ⟨middle,b,c,k,s,loadedBound⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.caller .portsLoad)
    (WordHashCommonBackendCPUBankEntry.ingressRun dataWidth state incoming) firstView
    (WordHashPhysicalCaller.ingress input WordHashCallerIngress.program reference) entered.1 entered.2.1 entered.2.2.1
  rw [WordHashCommonBackendCPUCoreCallback.caller_result] at c
  obtain ⟨following,fb,fc,fk,fs,refreshBound⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.refresh destination)
    (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .portsLoad) (WordHashCommonBackendCPUBankEntry.ingressRun dataWidth state incoming))
    middle (WordHashPhysicalCaller.raw (WordHashCommonFamily.callerCode .portsLoad)
      (WordHashPhysicalCaller.ingress input WordHashCallerIngress.program reference)) b c k
  rw [WordHashCommonBackendCPUHashRuntime.ABI_result dataWidth (.refresh destination) (WordHashABIBank.refreshCode destination) rfl] at fc
  change WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following)
    (WordHashCommonBackendBankFront.expected destination true input reference) at fc
  have sameRuntime : (fun (current : Live dataWidth) (observed : Incoming dataWidth current)=>
      WordHashCommonBackendCPUCoreCallback.run dataWidth (.refresh destination)
        (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .portsLoad) (WordHashCommonBackendCPUBankEntry.ingressRun dataWidth current observed)))=
      (fun current observed=>run dataWidth destination current observed) := by
    as_aux_lemma => unfold run;rfl
  rw [congrFun (congrFun sameRuntime state) incoming] at fb
  refine ⟨following,fb,fc,fk,fs.trans (s.trans (WordHashCommonBackendCPUBankFrameLeaves.ingress_stable _ _ _)),?_⟩
  have enteredBound : WordHashCommonBackendCPUIngress.charge dataWidth WordHashCallerIngress.program state≤2133 := by
    simpa only [WordHashCallerIngress.program_length] using entered.2.2.2.2.2
  change _+_+_≤_
  have summed (a b c allowance : Nat) (first : a≤2133) (second : b≤allowance+55) (third : c≤allowance+55) :
      a+b+c≤2*allowance+2243 := by
    as_aux_lemma => omega
  exact summed _ _ _ _ enteredBound loadedBound refreshBound

end DynamicLexBFS.WordHashCommonBackendCPURefreshFront
