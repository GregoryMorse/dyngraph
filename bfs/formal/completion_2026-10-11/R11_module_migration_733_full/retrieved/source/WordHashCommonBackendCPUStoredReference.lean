module
public import WordHashCommonBackendCPUTarget

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUStoredReference
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend register)

structure Rep (dataWidth : Nat) (physical : WordHashCommonRAM.Memory (layout dataWidth budget))
    (reference : WordHashStackPrimitive.Machine dataWidth) : Prop where
  memory : WordHashCommonBackendRepresentation.StoreRep (layout dataWidth budget) physical reference.core.store
  fields : ∀ field,physical (WordHashCommonBackendCPUStorage.address dataWidth (register (.extra field)))=
    WordHashCommonRAM.data (layout dataWidth budget) (WordHashCommonBackendRepresentation.field reference field)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

theorem transport (dataWidth : Nat) (physical : WordHashCommonRAM.Memory (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : WordHashCommonBackendCPUInstructions.Rep dataWidth physical logical)
    (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference) :
    Rep dataWidth physical reference := by
  constructor
  · obtain ⟨typed,typedRep,same⟩:=original.memory
    exact ⟨typed,WordHashCommonBackendCPUCache.typed_transport dataWidth physical logical represented typed typedRep,same⟩
  · intro field
    have bank:=represented.bank (register (.extra field))
    rw [WordHashCommonBackendCPUFields.get_backend] at bank
    exact bank.trans (original.fields field)

theorem initialized (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference) :
    Rep dataWidth (WordHashCommonBackendCPUStorage.install dataWidth logical (WordHashCommonBackendCPULenses.memory logical)).1 reference :=
  transport dataWidth _ logical (WordHashCommonBackendCPUInstructions.installed_rep dataWidth logical) reference original

end DynamicLexBFS.WordHashCommonBackendCPUStoredReference
