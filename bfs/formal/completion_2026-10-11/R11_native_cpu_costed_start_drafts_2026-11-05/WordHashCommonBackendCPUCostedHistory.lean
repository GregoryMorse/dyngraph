module
public import WordHashCommonBackendCPUCostedStart

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCostedHistory
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonBackendCPUInitializedHistory.run

def run (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (hword : 7<2^dataWidth) :=
  WordHashCommonBackendCPUInitializedHistory.run dataWidth base limit frame scratch draw inputs
    (WordHashCommonBackendCPUCostedStart.construct dataWidth (WordHashCommonBackendCPUResidentHistory.input dataWidth limit frame heap scratch draw)
      (WordHashCommonBackendCPUResidentHistory.physical dataWidth base heap))
    (WordHashCommonBackendCPUCostedStart.valid dataWidth (WordHashCommonBackendCPUResidentHistory.input dataWidth limit frame heap scratch draw)
      (WordHashCommonBackendCPUResidentHistory.physical dataWidth base heap)) hword

def startupCharge (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth) :=
  WordHashCommonBackendCPUCostedStart.charge dataWidth (WordHashCommonBackendCPUResidentHistory.input dataWidth limit frame heap scratch draw)
    (WordHashCommonBackendCPUResidentHistory.physical dataWidth base heap)

theorem run_refines (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit draw : Word dataWidth)
    (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (hword : 7<2^dataWidth)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val) (space : 79+8+4*(limit.val+1)≤capacity) :
    let actual:=run dataWidth base limit frame heap scratch draw inputs hword
    let expected:=WordHashInteriorHistory.start limit heap draw frame scratch inputs
    (∃ (output : WordHashCallerIngress.Input dataWidth) (lastControl : WordHashPhysicalControl.State dataWidth),
      Result dataWidth actual.1 output lastControl ∧ lastControl.core.sp=base ∧ actual.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→lastControl.core.store.heap a=expected.heap a) ∧
      startupCharge dataWidth base limit frame heap scratch draw=5*dataWidth+30*WordHashCommonROMInstall.nativeCode.length+752 := by
  let input:=WordHashCommonBackendCPUResidentHistory.input dataWidth limit frame heap scratch draw
  let physical:=WordHashCommonBackendCPUResidentHistory.physical dataWidth base heap
  obtain ⟨view,b,c,k,o⟩:=WordHashCommonBackendCPUCostedStart.result dataWidth input physical
  have trace:=WordHashCommonBackendCPUInitializedHistory.run_refines dataWidth base capacity limit draw frame heap scratch inputs
    (WordHashCommonBackendCPUResidentHistory.stack dataWidth base heap) (WordHashCommonBackendCPUCostedStart.construct dataWidth input physical)
    (WordHashCommonBackendCPUCostedStart.valid dataWidth input physical) hword view input physical b c k o
    (WordHashCommonBackendCPUResidentHistory.stack_rep dataWidth base capacity heap) (fun _ _=>rfl) layout limitSize space
  obtain ⟨output,lastControl,result,_,sp,frameEq,heapEq⟩:=trace
  exact ⟨⟨output,lastControl,result,sp,frameEq,heapEq⟩,WordHashCommonBackendCPUCostedStart.charge_exact dataWidth input physical⟩

theorem run_matches_physical (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit draw : Word dataWidth)
    (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (hword : 7<2^dataWidth)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val) (space : 79+8+4*(limit.val+1)≤capacity) :
    let actual:=run dataWidth base limit frame heap scratch draw inputs hword
    let expected:=WordHashPhysicalHistory.start base.val limit draw frame scratch inputs (WordHashCommonBackendCPUResidentHistory.physical dataWidth base heap).core
    (∃ (output : WordHashCallerIngress.Input dataWidth) (lastControl : WordHashPhysicalControl.State dataWidth),
      Result dataWidth actual.1 output lastControl ∧ actual.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→lastControl.core.store.heap a=expected.core.store.heap a) ∧
      startupCharge dataWidth base limit frame heap scratch draw=5*dataWidth+30*WordHashCommonROMInstall.nativeCode.length+752 := by
  have trace:=run_refines dataWidth base capacity limit draw frame heap scratch inputs hword layout limitSize space
  obtain ⟨output,lastControl,result,_,frameEq,heapEq⟩:=trace.1
  have original:=WordHashPhysicalHistory.start_agrees base.val capacity limit draw frame heap scratch inputs
    (WordHashCommonBackendCPUResidentHistory.stack dataWidth base heap) (WordHashCommonBackendCPUResidentHistory.physical dataWidth base heap).core
    (WordHashCommonBackendCPUResidentHistory.stack_rep dataWidth base capacity heap) (fun _ _=>rfl) layout limitSize space
  exact ⟨⟨output,lastControl,result,frameEq.trans original.1.symm,fun a ha=>(heapEq a ha).trans (original.2 a ha).symm⟩,trace.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUCostedHistory
