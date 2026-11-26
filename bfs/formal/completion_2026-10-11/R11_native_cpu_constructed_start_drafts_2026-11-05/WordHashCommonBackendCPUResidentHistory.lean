module
public import WordHashCommonBackendCPUColdHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUResidentHistory
open WordHashLookupPacket (Word word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUColdHistory.run

def physical (dataWidth : Nat) (base : Word dataWidth) (heap : Word dataWidth→Word dataWidth) : WordHashPhysicalControl.State dataWidth :=
  {core:=
    {store:=
      {registers:=fun _=>word dataWidth 0,
       heap:=heap},
     sp:=base,
     saved:=⟨word dataWidth 0,word dataWidth 0,word dataWidth 0,word dataWidth 0⟩,
     cursor:=word dataWidth 0},
   oldHead:=word dataWidth 0,
   oldCount:=word dataWidth 0,
   newHead:=word dataWidth 0,
   newCount:=word dataWidth 0}

def stack (dataWidth : Nat) (base : Word dataWidth) (heap : Word dataWidth→Word dataWidth) :=
  WordHashCommonBackendOwnedNativeContinuation.witnessStack [] heap (physical dataWidth base heap).core

def input (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth) :=
  WordHashMaterializedSetup.source limit frame heap scratch (word dataWidth 0) draw (word dataWidth 0)

def run (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (hword : 7<2^dataWidth) :=
  WordHashCommonBackendCPUColdHistory.run dataWidth base limit frame scratch draw inputs (input dataWidth limit frame heap scratch draw) (physical dataWidth base heap) hword

theorem stack_rep (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (heap : Word dataWidth→Word dataWidth) :
    WordHashPhysicalStack.Rep base.val capacity (stack dataWidth base heap) (physical dataWidth base heap).core :=
  WordHashCommonBackendOwnedNativeContinuation.witness_rep base.val capacity [] heap (physical dataWidth base heap).core
    (by simp only [physical,List.length_nil,Nat.add_zero]) (Nat.zero_le _) True.intro (fun _ _=>rfl)

theorem run_refines (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit draw : Word dataWidth)
    (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (hword : 7<2^dataWidth)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : 79+8+4*(limit.val+1)≤capacity) :
    let actual:=run dataWidth base limit frame heap scratch draw inputs hword
    let expected:=WordHashInteriorHistory.start limit heap draw frame scratch inputs
    ∃ (output : WordHashCallerIngress.Input dataWidth) (lastControl : WordHashPhysicalControl.State dataWidth),
      Result dataWidth actual.1 output lastControl ∧ lastControl.core.sp=base ∧ actual.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→lastControl.core.store.heap a=expected.heap a := by
  have result:=WordHashCommonBackendCPUColdHistory.run_refines dataWidth base capacity limit draw frame heap scratch inputs (stack dataWidth base heap)
    (input dataWidth limit frame heap scratch draw) (physical dataWidth base heap) hword (stack_rep dataWidth base capacity heap) (fun _ _=>rfl) layout limitSize space
  obtain ⟨output,lastControl,represented,_,sp,frameEq,heapEq⟩:=result
  exact ⟨output,lastControl,represented,sp,frameEq,heapEq⟩

theorem run_matches_physical (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit draw : Word dataWidth)
    (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (hword : 7<2^dataWidth)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val)
    (space : 79+8+4*(limit.val+1)≤capacity) :
    let actual:=run dataWidth base limit frame heap scratch draw inputs hword
    let expected:=WordHashPhysicalHistory.start base.val limit draw frame scratch inputs (physical dataWidth base heap).core
    ∃ (output : WordHashCallerIngress.Input dataWidth) (lastControl : WordHashPhysicalControl.State dataWidth),
      Result dataWidth actual.1 output lastControl ∧ actual.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→lastControl.core.store.heap a=expected.core.store.heap a :=
  WordHashCommonBackendCPUColdHistory.run_matches_physical dataWidth base capacity limit draw frame heap scratch inputs (stack dataWidth base heap)
    (input dataWidth limit frame heap scratch draw) (physical dataWidth base heap) hword (stack_rep dataWidth base capacity heap) (fun _ _=>rfl) layout limitSize space

end DynamicLexBFS.WordHashCommonBackendCPUResidentHistory
