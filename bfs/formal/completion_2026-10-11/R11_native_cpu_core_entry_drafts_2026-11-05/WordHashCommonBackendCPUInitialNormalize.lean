module
public import WordHashCommonBackendCPUInitialSemantics

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitialNormalize
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedFrame.run WordHashCommonBackendCPUOwnedFrame.profile
  WordHashCommonBackendCPUInitialCapture.run WordHashCommonBackendCPUInitialCapture.profile
  WordHashCommonBackendCPUInitialCounters.run WordHashCommonBackendCPUInitialCounters.profile

def framed (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedFrame.run dataWidth .normalize state valid

def captured (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUInitialCapture.run dataWidth (framed dataWidth state valid)

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUInitialCounters.run dataWidth (captured dataWidth state valid)

def profile (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Nat :=
  (run dataWidth state valid,(WordHashCommonBackendCPUOwnedFrame.profile dataWidth .normalize state valid).2+
    (WordHashCommonBackendCPUInitialCapture.profile dataWidth (framed dataWidth state valid)).2+
    (WordHashCommonBackendCPUInitialCounters.profile dataWidth (captured dataWidth state valid)).2)

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical))
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view (WordHashCommonBackendIncomingBuild.input physical)) :
    Result dataWidth (run dataWidth state valid) (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core)
        (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core) ∧
      (profile dataWidth state valid).2≤WordHashCommonROMNativeCall.allowance+2992 := by
  have frame:=WordHashCommonBackendCPUOwnedFrame.correct_cost dataWidth .normalize state valid view
    (WordHashCommonBackendIncomingBuild.input physical) (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical)
    bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=frame.1
  have capture:=WordHashCommonBackendCPUInitialCapture.correct_cost dataWidth (framed dataWidth state valid) middle
    (WordHashCommonBackendIncomingBuild.input physical)
    (WordHashCommonBackendOwnedFrame.reference .normalize (WordHashCommonBackendIncomingBuild.input physical)
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical)) b c k o
  obtain ⟨following,fb,fc,fk,fo⟩:=capture.1
  have counters:=WordHashCommonBackendCPUInitialCounters.correct_cost dataWidth (captured dataWidth state valid) following
    (WordHashCommonBackendOwnedFrameCapture.output (WordHashCommonBackendIncomingBuild.input physical)
      (WordHashCommonBackendOwnedFrame.reference .normalize (WordHashCommonBackendIncomingBuild.input physical)
        (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical)).core)
    (WordHashCommonBackendOwnedFrame.reference .normalize (WordHashCommonBackendIncomingBuild.input physical)
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical)).core fb fc.1 fk fo
  rw [WordHashCommonBackendCPUInitialSemantics.captured_input,WordHashCommonBackendCPUInitialSemantics.frame_core] at counters
  have scalar (a b c allowance : Nat) (ha : a≤allowance+1960) (hb : b≤840) (hc : c≤192) : a+b+c≤allowance+2992 := by
    as_aux_lemma => omega
  exact ⟨counters.1,scalar _ _ _ _ frame.2 capture.2 counters.2⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid) :=
  WordHashCommonBackendCPUInitialCounters.valid_after dataWidth (captured dataWidth state valid)
    (WordHashCommonBackendCPUInitialCapture.valid_after dataWidth (framed dataWidth state valid)
      (WordHashCommonBackendCPUOwnedFrame.valid_after dataWidth .normalize state valid))

end DynamicLexBFS.WordHashCommonBackendCPUInitialNormalize
