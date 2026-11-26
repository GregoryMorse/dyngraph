module
public import WordHashCommonBackendCPUHistoryABIWork
public import WordHashCommonBackendCPUResidentProfile

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUResidentABIWork
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonBackendCPUInitializeFull.bound WordHashCommonBackendCPUBudgetStep.factor

def factor : Nat := WordHashCommonBackendCPUInitializeFull.bound+WordHashCommonBackendCPUBudgetStep.factor

theorem charge_work (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit draw : Word dataWidth)
    (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (hword : 7<2^dataWidth)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val) (space : 79+8+4*(limit.val+1)≤capacity) :
    (WordHashCommonBackendCPUResidentProfile.run dataWidth base limit frame heap scratch draw inputs hword).2≤
      5*dataWidth+30*WordHashCommonROMInstall.nativeCode.length+752+
        factor*((WordHashABIResidentHistory.start limit heap draw frame scratch inputs).work+1) := by
  let input:=WordHashCommonBackendCPUResidentHistory.input dataWidth limit frame heap scratch draw
  let physical:=WordHashCommonBackendCPUResidentHistory.physical dataWidth base heap
  obtain ⟨view,b,c,k,o⟩:=WordHashCommonBackendCPUCostedStart.result dataWidth input physical
  have history:=WordHashCommonBackendCPUHistoryABIWork.initialized_charge dataWidth base capacity limit draw frame heap scratch inputs
    (WordHashCommonBackendCPUResidentHistory.stack dataWidth base heap) (WordHashCommonBackendCPUCostedStart.construct dataWidth input physical)
    (WordHashCommonBackendCPUCostedStart.valid dataWidth input physical) hword view input physical b c k o
    (WordHashCommonBackendCPUResidentHistory.stack_rep dataWidth base capacity heap) (fun _ _=>rfl) layout limitSize space
  have enlarge : WordHashCommonBackendCPUInitializeFull.bound+
      WordHashCommonBackendCPUBudgetStep.factor*(WordHashABIResidentHistory.start limit heap draw frame scratch inputs).work≤
      factor*((WordHashABIResidentHistory.start limit heap draw frame scratch inputs).work+1) := by
    unfold factor
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add]
    omega
  have total:=Nat.add_le_add_left (Nat.le_trans history enlarge) (WordHashCommonBackendCPUCostedStart.charge dataWidth input physical)
  have endpoint : WordHashCommonBackendCPUCostedStart.charge dataWidth input physical+
      factor*((WordHashABIResidentHistory.start limit heap draw frame scratch inputs).work+1)=
      5*dataWidth+30*WordHashCommonROMInstall.nativeCode.length+752+
        factor*((WordHashABIResidentHistory.start limit heap draw frame scratch inputs).work+1) := by
    rw [WordHashCommonBackendCPUCostedStart.charge_exact]
  rw [endpoint] at total
  exact total

theorem correct_work (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit draw : Word dataWidth)
    (frame : Frame dataWidth) (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth)
    (inputs : List (WordHashSeedProducerHistory.Input dataWidth)) (hword : 7<2^dataWidth)
    (layout : WordHashPhysicalHistory.Layout base.val capacity limit) (limitSize : 4≤limit.val) (space : 79+8+4*(limit.val+1)≤capacity) :
    let actual:=WordHashCommonBackendCPUResidentProfile.run dataWidth base limit frame heap scratch draw inputs hword
    let expected:=WordHashInteriorHistory.start limit heap draw frame scratch inputs
    (∃ (output : WordHashCallerIngress.Input dataWidth) (last : WordHashPhysicalControl.State dataWidth),
      Result dataWidth actual.1.1 output last ∧ last.core.sp=base ∧ actual.1.2=expected.frame ∧
      ∀ a,WordHashPhysicalStack.outside base.val capacity a→last.core.store.heap a=expected.heap a) ∧
      actual.2≤5*dataWidth+30*WordHashCommonROMInstall.nativeCode.length+752+
        factor*((WordHashABIResidentHistory.start limit heap draw frame scratch inputs).work+1) := by
  exact ⟨(WordHashCommonBackendCPUResidentProfile.run_refines dataWidth base capacity limit draw frame heap scratch inputs hword layout limitSize space).1,
    charge_work dataWidth base capacity limit draw frame heap scratch inputs hword layout limitSize space⟩

end DynamicLexBFS.WordHashCommonBackendCPUResidentABIWork
