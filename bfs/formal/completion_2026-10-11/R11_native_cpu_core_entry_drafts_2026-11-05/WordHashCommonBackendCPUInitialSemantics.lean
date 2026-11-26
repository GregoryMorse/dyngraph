module
public import WordHashCommonBackendCPUInitialCapture
public import WordHashCommonBackendOwnedCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitialSemantics

theorem frame_core (dataWidth : Nat) (physical : WordHashPhysicalStack.State dataWidth) :
    (WordHashCommonBackendOwnedFrame.reference .normalize (WordHashCommonBackendIncomingBuild.input physical)
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical)).core=
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core := by
  simpa only [WordHashCommonBackendOwnedNormalizeEntry.reference,WordHashPhysicalCore.control] using
    WordHashCommonBackendOwnedFrame.normalize_exact dataWidth (WordHashCommonBackendIncomingBuild.input physical)
      (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical)

theorem captured_input (dataWidth : Nat) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendOwnedFrameCapture.output (WordHashCommonBackendIncomingBuild.input physical)
      (WordHashCommonBackendOwnedFrame.reference .normalize (WordHashCommonBackendIncomingBuild.input physical)
        (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical)).core=
      WordHashCommonBackendOwnedNormalizeEntry.outputInput physical := by
  rw [frame_core]
  rfl

end DynamicLexBFS.WordHashCommonBackendCPUInitialSemantics
