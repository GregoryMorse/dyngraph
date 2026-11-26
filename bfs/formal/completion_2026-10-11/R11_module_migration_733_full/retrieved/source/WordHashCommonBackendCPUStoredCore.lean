module
public import WordHashCommonBackendCPUActionSetup
public import WordHashCommonBackendCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUStoredCore
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def CoreRep (dataWidth : Nat) (memory : WordHashCommonRAM.Memory (layout dataWidth budget))
    (reference : WordHashPhysicalStack.State dataWidth) : Prop :=
  ∃ address value,WordHashCommonBackendCPUStoredReference.Rep dataWidth memory ⟨reference,address,value⟩

theorem transport (dataWidth : Nat) (memory : WordHashCommonRAM.Memory (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : WordHashCommonBackendCPUInstructions.Rep dataWidth memory logical)
    (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) :
    CoreRep dataWidth memory reference := by
  obtain ⟨address,value,rep⟩:=original
  exact ⟨address,value,WordHashCommonBackendCPUStoredReference.transport dataWidth memory logical represented _ rep⟩

theorem initialized (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) :
    CoreRep dataWidth (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1 reference :=
  transport dataWidth _ logical (WordHashCommonBackendCPUInstructions.installed_rep dataWidth logical) reference original

end DynamicLexBFS.WordHashCommonBackendCPUStoredCore
