module
public import WordHashCommonBackendCPUConstructedState

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUColdHistory
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashInteriorUnlinkCost (StackState)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUInitializedHistory.run

def run (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (hword : 7<2^dataWidth) :=
  WordHashCommonBackendCPUInitializedHistory.run dataWidth base limit frame scratch draw inputs (WordHashCommonBackendCPUConstructedState.construct dataWidth input physical)
    (WordHashCommonBackendCPUConstructedState.valid dataWidth input physical) hword

theorem run_refines (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit draw : Word dataWidth)
    (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (stack : StackState dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (hword : 7<2^dataWidth)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let actual:=run dataWidth base limit frame scratch draw inputs input physical hword
    let expected:=WordHashInteriorHistory.start limit heap draw frame scratch inputs
    ∃ (output : Input dataWidth) (lastControl : WordHashPhysicalControl.State dataWidth),
      Result dataWidth actual.1 output lastControl ∧ WordHashPhysicalStack.StackRep base.val stack.words lastControl.core.store.heap ∧
      lastControl.core.sp=physical.core.sp ∧ actual.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→lastControl.core.store.heap a=expected.heap a :=
  WordHashCommonBackendCPUInitializedHistory.run_refines dataWidth base capacity limit draw frame heap scratch inputs stack
    (WordHashCommonBackendCPUConstructedState.construct dataWidth input physical) (WordHashCommonBackendCPUConstructedState.valid dataWidth input physical) hword
    (WordHashCommonBackendCPUInitialView.view dataWidth input physical) input physical (WordHashCommonBackendCPUConstructedState.bank dataWidth input physical)
    (WordHashCommonBackendCPUInitialView.control dataWidth input physical) (WordHashCommonBackendCPUInitialView.cache dataWidth physical)
    (WordHashCommonBackendCPUInitialView.owned dataWidth input physical) represented memory layout limitSize space

theorem run_matches_physical (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit draw : Word dataWidth)
    (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (stack : StackState dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (hword : 7<2^dataWidth)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    let actual:=run dataWidth base limit frame scratch draw inputs input physical hword
    let expected:=WordHashPhysicalHistory.start base.val limit draw frame scratch inputs physical.core
    ∃ (output : Input dataWidth) (lastControl : WordHashPhysicalControl.State dataWidth),
      Result dataWidth actual.1 output lastControl ∧ actual.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→lastControl.core.store.heap a=expected.core.store.heap a :=
  WordHashCommonBackendCPUInitializedHistory.run_matches_physical dataWidth base capacity limit draw frame heap scratch inputs stack
    (WordHashCommonBackendCPUConstructedState.construct dataWidth input physical) (WordHashCommonBackendCPUConstructedState.valid dataWidth input physical) hword
    (WordHashCommonBackendCPUInitialView.view dataWidth input physical) input physical (WordHashCommonBackendCPUConstructedState.bank dataWidth input physical)
    (WordHashCommonBackendCPUInitialView.control dataWidth input physical) (WordHashCommonBackendCPUInitialView.cache dataWidth physical)
    (WordHashCommonBackendCPUInitialView.owned dataWidth input physical) represented memory layout limitSize space

end DynamicLexBFS.WordHashCommonBackendCPUColdHistory
