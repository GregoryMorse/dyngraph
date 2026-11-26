module
public import WordHashCommonBackendCPUBudgetCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBudgetStep

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashInteriorUnlinkCost (StackState)

attribute [local irreducible] WordHashCommonBackendCPUBudgetCore.callScale
  WordHashCommonBackendNativeStepPhysicalCharge.factor WordHashABIResidentStep.execute

def factor : Nat := WordHashCommonBackendCPUBudgetCore.callScale*WordHashCommonBackendNativeStepPhysicalCharge.factor

theorem charge (dataWidth : Nat) (base : Word dataWidth) (capacity : Nat) (limit : Word dataWidth)
    (frame : Frame dataWidth) (scratch : Packet dataWidth) (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth)
    (hword : 7<2^dataWidth) (heap : Word dataWidth→Word dataWidth) (stack : StackState dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth)
    (represented : WordHashPhysicalStack.Rep base.val capacity stack physical.core)
    (memory : ∀ a,WordHashPhysicalStack.outside base.val capacity a→stack.store.heap a=heap a)
    (geometry : WordHashPhysicalCore.Geometry base.val capacity limit frame)
    (limits : WordHashPhysicalAdmission.Limits limit frame)
    (space : stack.words.length+79+8+4*(limit.val+1)≤capacity) :
    WordHashCommonBackendCPUCompleteCall.bound dataWidth base limit frame scratch edit raw physical≤
      factor*(WordHashABIResidentStep.execute limit frame heap scratch edit raw).work := by
  have compared:=WordHashCommonBackendCPUBudgetCore.call dataWidth base limit frame scratch edit raw physical
  have original:=WordHashCommonBackendNativeStepPhysicalCharge.charge base capacity limit frame scratch edit raw hword
    heap stack physical represented memory geometry limits space
  have scaled:=Nat.mul_le_mul_left WordHashCommonBackendCPUBudgetCore.callScale original
  rw [←Nat.mul_assoc] at scaled
  exact Nat.le_trans compared scaled

end DynamicLexBFS.WordHashCommonBackendCPUBudgetStep
