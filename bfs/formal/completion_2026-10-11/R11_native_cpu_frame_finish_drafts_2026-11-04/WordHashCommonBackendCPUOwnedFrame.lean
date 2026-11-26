module
public import WordHashCommonBackendCPUOwnedFramePrepared

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedFrame
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedFrameInput (Action callInput caller code context)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller (caller action))
    (WordHashCommonBackendCPUOwnedFramePrepared.entered dataWidth
      (WordHashCommonBackendCPUOwnedFramePrepared.prepare dataWidth action state valid)
      (WordHashCommonBackendCPUOwnedFramePrepared.incoming dataWidth action state valid))

def profile (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Nat :=
  let prepared:=WordHashCommonBackendCPUOwnedFramePrepared.prepare dataWidth action state valid
  let entered:=WordHashCommonBackendCPUOwnedFramePrepared.entered dataWidth prepared
    (WordHashCommonBackendCPUOwnedFramePrepared.incoming dataWidth action state valid)
  (run dataWidth action state valid,WordHashCommonBackendCPUOwnedFramePrepared.prepareCharge dataWidth action state+
    WordHashCommonBackendCPUIngress.charge dataWidth WordHashInteriorFrame.loadCode prepared+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.caller (caller action)))) entered.val).2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUUnlinkLeaves.frame

theorem correct_cost (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth action state valid) input (WordHashCommonBackendOwnedFrame.reference action input physical) ∧
      (profile dataWidth action state valid).2≤WordHashCommonROMNativeCall.allowance+1960 := by
  have prepared:=WordHashCommonBackendCPUOwnedFramePrepared.correct_cost dataWidth action state valid logical input physical bank control cache owned
  obtain ⟨middle,mb,mc,mk,mo⟩:=prepared.1
  have entered:=WordHashCommonBackendCPUIngress.correct_cost dataWidth WordHashInteriorFrame.loadCode
    (WordHashCommonBackendCPUOwnedFramePrepared.prepare dataWidth action state valid) (callInput action input physical) prepared.2.1
    middle physical.core mb mc.1 mk
  rw [←WordHashCommonBackendCPUOwnedFramePrepared.entered_eq dataWidth
    (WordHashCommonBackendCPUOwnedFramePrepared.prepare dataWidth action state valid)
    (WordHashCommonBackendCPUOwnedFramePrepared.incoming dataWidth action state valid)
    (callInput action input physical) prepared.2.1] at entered
  obtain ⟨ib,ic,ik,_,_,loadBound⟩:=entered
  obtain ⟨following,fb,fc,fk,fs,callBound⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.caller (caller action))
    (WordHashCommonBackendCPUOwnedFramePrepared.entered dataWidth
      (WordHashCommonBackendCPUOwnedFramePrepared.prepare dataWidth action state valid)
      (WordHashCommonBackendCPUOwnedFramePrepared.incoming dataWidth action state valid))
    (WordHashCommonBackendCPUIngress.after dataWidth WordHashInteriorFrame.loadCode middle) _ ib ic ik
  rw [WordHashCommonBackendCPUCoreCallback.caller_result,WordHashCommonBackendOwnedFrameInput.caller_code,
    WordHashCommonBackendOwnedFrameInput.ingress_exact] at fc
  have result:=WordHashCommonBackendCPUOwnedFrames.lift dataWidth (run dataWidth action state valid) middle following input physical
    (WordHashPhysicalCaller.raw (WordHashCallerIR.lift (code action)) (WordHashPhysicalFrame.load input.frame (context action physical) physical.core))
    mc mo fb fc fk (fs.trans (WordHashCommonBackendCPUBankFrameLeaves.ingress_stable dataWidth WordHashInteriorFrame.loadCode middle))
  rw [←WordHashCommonBackendOwnedFrame.reference_raw dataWidth action input physical] at result
  rw [WordHashCommonBackendOwnedFrameInput.load_code_length] at loadBound
  have scalar (first loaded called allowance : Nat) (hfirst : first≤1392) (hload : loaded≤27*19) (hcall : called≤allowance+55) :
      first+loaded+called≤allowance+1960 := by as_aux_lemma => omega
  exact ⟨result,scalar _ _ _ _ prepared.2.2 loadBound callBound⟩

theorem valid_after (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth action state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth action state ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedFrame
