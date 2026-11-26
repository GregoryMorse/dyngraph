module
public import WordHashCommonBackendCPUInitialView

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUConstructedState
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPULookupRound (Live Ready)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCallerIngress (Input)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def raw (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) :=
  let before:=(WordHashCommonBackendCPUInitialView.native dataWidth physical).machine
  {before with core:={before.core with memory:=(WordHashCommonBackendCPUStorage.install dataWidth (WordHashCommonBackendCPUInitialView.view dataWidth input physical) before.core.memory).1}}

theorem bank (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUInstructions.Rep dataWidth (raw dataWidth input physical).core.memory (WordHashCommonBackendCPUInitialView.view dataWidth input physical) :=
  WordHashCommonBackendCPUInstructions.installed_rep dataWidth (WordHashCommonBackendCPUInitialView.view dataWidth input physical)

theorem ready (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Ready dataWidth (raw dataWidth input physical) :=
  ⟨WordHashCommonBackendCPUInitialView.view dataWidth input physical,physical.core,bank dataWidth input physical,
    WordHashCommonBackendCPUInitialView.core dataWidth physical,WordHashCommonBackendCPUInitialView.cache dataWidth physical⟩

def construct (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Live dataWidth :=
  ⟨raw dataWidth input physical,ready dataWidth input physical⟩

theorem result (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Result dataWidth (construct dataWidth input physical) input physical :=
  ⟨WordHashCommonBackendCPUInitialView.view dataWidth input physical,bank dataWidth input physical,
    WordHashCommonBackendCPUInitialView.control dataWidth input physical,WordHashCommonBackendCPUInitialView.cache dataWidth physical,
    WordHashCommonBackendCPUInitialView.owned dataWidth input physical⟩

theorem valid (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Valid dataWidth (construct dataWidth input physical) :=
  WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical (result dataWidth input physical)

end DynamicLexBFS.WordHashCommonBackendCPUConstructedState
