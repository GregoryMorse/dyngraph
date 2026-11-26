module
public import WordHashCommonBackendCPUBudgetDual
public import WordHashCommonBackendCPUCompleteCall
public import WordHashCommonBackendNativeStepPhysicalCharge

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBudgetCore

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendOwnedArguments (Arguments)
open WordHashCommonROMNativeCall (allowance)
open WordHashCommonBackendCPUBudgetPut (scale)

attribute [local irreducible] allowance WordHashCommonBackendCPUInitialEntry.bound WordHashCommonBackendCPUFrontend.bound
  WordHashCommonBackendCPUCore.bound WordHashCommonBackendOwnedCore.charge WordHashCommonBackendOwnedCoreBody.charge
  WordHashCommonBackendCPUCoreCall.bound WordHashCommonBackendOwnedCoreCall.charge
  WordHashCommonBackendCPUProtectedCore.bound WordHashCommonBackendOwnedProtectedCall.charge
  WordHashCommonBackendCPUProtectedFinish.bound WordHashCommonBackendOwnedProtectedFinish.charge
  WordHashCommonBackendCPUAccepted.bound WordHashCommonBackendOwnedAccepted.charge
  WordHashCommonBackendCPUDispatch.bound WordHashCommonBackendOwnedDispatch.bound
  WordHashCommonBackendOwnedFrontend.reference WordHashCommonBackendOwnedFrontend.bound WordHashCommonBackendOwnedNativeStep.bound

def coreScale : Nat := WordHashCommonBackendCPUInitialEntry.bound+scale
def coreCallScale : Nat := 3525+coreScale
def protectedScale : Nat :=
  (448*WordHashCommonBackendOwnedProtectedCall.saveCode.length+448*WordHashCommonBackendOwnedProtectedCall.restoreCode.length)+coreCallScale
def finishScale : Nat := allowance+3476+protectedScale
def dispatchScale : Nat := finishScale+(allowance+1679)
def stepScale : Nat := WordHashCommonBackendCPUFrontend.bound+dispatchScale
def callScale : Nat := 600+stepScale

theorem pad (extra ratio value total : Nat) (bounded : value≤ratio*total) (positive : 1≤total) :
    extra+value≤(extra+ratio)*total := by
  have fixed : extra≤extra*total := by simpa (config := { implicitDefEqProofs := false }) only [Nat.mul_one] using Nat.mul_le_mul_left extra positive
  simpa (config := { implicitDefEqProofs := false }) only [Nat.add_mul] using Nat.add_le_add fixed bounded

theorem core (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendCPUCore.bound dataWidth base edit physical≤coreScale*WordHashCommonBackendOwnedCore.charge base edit physical := by
  have child:=WordHashCommonBackendCPUBudgetDual.core_body dataWidth base edit
    (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical) (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core
  have included : WordHashCommonBackendOwnedCoreBody.charge base edit (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core≤WordHashCommonBackendOwnedCore.charge base edit physical := by
    unfold WordHashCommonBackendOwnedCore.charge
    omega
  have positive : 1≤WordHashCommonBackendOwnedCore.charge base edit physical := by
    unfold WordHashCommonBackendOwnedCore.charge WordHashCommonBackendOwnedCoreBody.charge
    omega
  unfold WordHashCommonBackendCPUCore.bound coreScale
  exact pad _ _ _ _ (Nat.le_trans child (Nat.mul_le_mul_left scale included)) positive

theorem core_call (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUCoreCall.bound dataWidth base kind args physical≤coreCallScale*WordHashCommonBackendOwnedCoreCall.charge base kind args physical := by
  have child:=core dataWidth base kind (WordHashCommonBackendOwnedMarshal.reference args physical).core
  have included : WordHashCommonBackendOwnedCore.charge base kind (WordHashCommonBackendOwnedMarshal.reference args physical).core≤
      WordHashCommonBackendOwnedCoreCall.charge base kind args physical := by unfold WordHashCommonBackendOwnedCoreCall.charge;omega
  have positive : 1≤WordHashCommonBackendOwnedCoreCall.charge base kind args physical := by unfold WordHashCommonBackendOwnedCoreCall.charge;omega
  unfold WordHashCommonBackendCPUCoreCall.bound coreCallScale
  exact pad _ _ _ _ (Nat.le_trans child (Nat.mul_le_mul_left coreScale included)) positive

theorem protected_core (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUProtectedCore.bound dataWidth base kind args physical≤
      protectedScale*WordHashCommonBackendOwnedProtectedCall.charge base kind args physical := by
  have child:=core_call dataWidth base kind args (WordHashCommonBackendOwnedProtectedCall.savedPhysical base physical)
  have included : WordHashCommonBackendOwnedCoreCall.charge base kind args (WordHashCommonBackendOwnedProtectedCall.savedPhysical base physical)≤
      WordHashCommonBackendOwnedProtectedCall.charge base kind args physical := by unfold WordHashCommonBackendOwnedProtectedCall.charge;omega
  have positive : 1≤WordHashCommonBackendOwnedProtectedCall.charge base kind args physical := by
    unfold WordHashCommonBackendOwnedProtectedCall.charge WordHashCommonBackendOwnedCoreCall.charge
    omega
  have joined:=pad (448*WordHashCommonBackendOwnedProtectedCall.saveCode.length+448*WordHashCommonBackendOwnedProtectedCall.restoreCode.length)
    coreCallScale _ _ (Nat.le_trans child (Nat.mul_le_mul_left coreCallScale included)) positive
  unfold WordHashCommonBackendCPUProtectedCore.bound protectedScale
  omega

theorem protected_finish (dataWidth : Nat) (base : Word dataWidth) (kind : Edit) (args : Arguments dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUProtectedFinish.bound dataWidth base kind args physical≤
      finishScale*WordHashCommonBackendOwnedProtectedFinish.charge base kind args physical := by
  have child:=protected_core dataWidth base kind args physical
  have included : WordHashCommonBackendOwnedProtectedCall.charge base kind args physical≤
      WordHashCommonBackendOwnedProtectedFinish.charge base kind args physical := by unfold WordHashCommonBackendOwnedProtectedFinish.charge;omega
  have positive : 1≤WordHashCommonBackendOwnedProtectedFinish.charge base kind args physical := by unfold WordHashCommonBackendOwnedProtectedFinish.charge;omega
  have joined:=pad (allowance+3476) protectedScale _ _ (Nat.le_trans child (Nat.mul_le_mul_left protectedScale included)) positive
  unfold WordHashCommonBackendCPUProtectedFinish.bound finishScale
  rw [Nat.add_comm (WordHashCommonBackendCPUProtectedCore.bound dataWidth base kind args physical) (allowance+3476)]
  exact joined

theorem accepted (dataWidth : Nat) (base limit : Word dataWidth) (next : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUAccepted.bound dataWidth base limit next scratch edit physical≤
      finishScale*WordHashCommonBackendOwnedAccepted.charge base limit next scratch edit physical := by
  unfold WordHashCommonBackendCPUAccepted.bound WordHashCommonBackendOwnedAccepted.charge
  exact protected_finish dataWidth base (WordHashCommonBackendOwnedEditArguments.kind edit)
    (WordHashCommonBackendOwnedEditArguments.arguments limit next scratch edit) physical

theorem dispatch (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth) (edit : WordHashResizeMode.Edit dataWidth)
    (next : Option (Frame dataWidth)) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUDispatch.bound dataWidth base limit scratch edit next physical≤
      dispatchScale*WordHashCommonBackendOwnedDispatch.bound base limit scratch edit next physical := by
  unfold WordHashCommonBackendCPUDispatch.bound
  cases next with
  | none =>
    have positive : 1≤WordHashCommonBackendOwnedDispatch.bound base limit scratch edit none physical := by
      unfold WordHashCommonBackendOwnedDispatch.bound
      omega
    have fixed : allowance+1679≤(allowance+1679)*WordHashCommonBackendOwnedDispatch.bound base limit scratch edit none physical := by
      simpa (config := { implicitDefEqProofs := false }) only [Nat.mul_one] using Nat.mul_le_mul_left (allowance+1679) positive
    have included : allowance+1679≤dispatchScale := Nat.le_add_left _ _
    exact Nat.le_trans fixed (Nat.mul_le_mul_right _ included)
  | some frame =>
    have child:=accepted dataWidth base limit frame scratch edit physical
    have included : WordHashCommonBackendOwnedAccepted.charge base limit frame scratch edit physical≤
        WordHashCommonBackendOwnedDispatch.bound base limit scratch edit (some frame) physical := by
      unfold WordHashCommonBackendOwnedDispatch.bound
      dsimp only
      omega
    have bigger : finishScale≤dispatchScale := Nat.le_add_right _ _
    exact Nat.le_trans (Nat.le_trans child (Nat.mul_le_mul_left finishScale included)) (Nat.mul_le_mul_right _ bigger)

theorem step_positive (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    1≤WordHashCommonBackendOwnedNativeStep.bound base limit frame scratch edit raw physical := by
  unfold WordHashCommonBackendOwnedNativeStep.bound
  dsimp only
  unfold WordHashCommonBackendOwnedDispatch.bound
  omega

theorem step (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUCompleteStep.bound dataWidth base limit frame scratch edit raw physical≤
      stepScale*WordHashCommonBackendOwnedNativeStep.bound base limit frame scratch edit raw physical := by
  let front:=WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical
  have child:=dispatch dataWidth base limit scratch edit front.2 front.1
  have included : WordHashCommonBackendOwnedDispatch.bound base limit scratch edit front.2 front.1≤
      WordHashCommonBackendOwnedNativeStep.bound base limit frame scratch edit raw physical := by
    dsimp only [front]
    unfold WordHashCommonBackendOwnedNativeStep.bound
    dsimp only
    omega
  unfold WordHashCommonBackendCPUCompleteStep.bound stepScale
  exact pad _ _ _ _ (Nat.le_trans child (Nat.mul_le_mul_left dispatchScale included)) (step_positive dataWidth base limit frame scratch edit raw physical)

theorem call (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUCompleteCall.bound dataWidth base limit frame scratch edit raw physical≤
      callScale*WordHashCommonBackendOwnedNativeStep.bound base limit frame scratch edit raw physical := by
  have child:=step dataWidth base limit frame scratch edit raw physical
  have joined:=pad 600 stepScale _ _ child (step_positive dataWidth base limit frame scratch edit raw physical)
  unfold WordHashCommonBackendCPUCompleteCall.bound callScale
  omega

end DynamicLexBFS.WordHashCommonBackendCPUBudgetCore
