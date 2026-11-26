module
public import WordHashCommonBackendCPUCommit

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCache
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPULenses (memory)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendCPUPrimitive (project)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

theorem typed_transport (dataWidth : Nat) (physical : WordHashCommonRAM.Memory (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical logical)
    (typed : WordHashCommonRAM.Typed (layout dataWidth budget))
    (original : WordHashCommonRAM.Rep (layout dataWidth budget) (memory logical) typed) :
    WordHashCommonRAM.Rep (layout dataWidth budget) physical typed := by
  constructor
  · intro target
    rw [represented.outside _ (WordHashCommonBackendCPUInstructions.old_region_outside dataWidth .heap _ (WordHashCommonRAM.data_within _ _))]
    exact original.heap target
  · intro target
    rw [represented.outside _ (WordHashCommonBackendCPUInstructions.old_region_outside dataWidth .registers _ (WordHashCommonLayout.register_within _ _))]
    exact original.registers target
  · intro target
    rw [represented.outside _ (WordHashCommonBackendCPUInstructions.old_region_outside dataWidth .scratch _ (WordHashCommonLayout.scratch_within _ _))]
    exact original.scratch target
  · rw [represented.outside _ (WordHashCommonBackendCPUInstructions.old_region_outside dataWidth .control _ (WordHashCommonLayout.control_within _ _ (by decide)))]
    exact original.pc

theorem directory_transport (dataWidth : Nat) (physical : WordHashCommonRAM.Memory (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical logical)
    (original : WordHashCommonROMDirectoryIndex.Loaded dataWidth (memory logical)) :
    WordHashCommonROMDirectoryIndex.Loaded dataWidth physical := by
  intro slot inside
  rw [represented.outside _ (WordHashCommonBackendCPUInstructions.reserved_outside dataWidth _ (WordHashCommonROMDirectoryIndex.slot_room slot inside))]
  exact original slot inside

theorem image_transport (dataWidth : Nat) (physical : WordHashCommonRAM.Memory (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical logical)
    (pc : Nat) (ops : List WordHashCommonLoaderPlan.Op) (room : pc+ops.length≤WordHashCommonPlanCatalogue.capacity)
    (original : WordHashCommonROMInstall.ImageLoaded dataWidth budget (memory logical) pc ops) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget physical pc ops := by
  induction ops generalizing pc with
  | nil => trivial
  | cons op rest ih =>
    constructor
    · intro field inside
      have pcRoom : pc≤WordHashCommonPlanCatalogue.capacity := by simp only [List.length_cons] at room;omega
      have arithmetic (capacity pc field : Nat) (hp : pc≤capacity) (hf : field<6) : 6*pc+field<6*capacity+128 := by omega
      have fieldRoom : 6*pc+field<budget := by unfold budget;exact arithmetic _ _ _ pcRoom inside
      change physical (WordHashCommonROMLayout.address dataWidth budget (6*pc+field))=_
      rw [represented.outside _ (WordHashCommonBackendCPUInstructions.reserved_outside dataWidth _ fieldRoom)]
      exact original.1 field inside
    · exact ih (pc+1) (by simp only [List.length_cons] at room;omega) original.2

theorem rom_transport (dataWidth : Nat) (physical : WordHashCommonRAM.Memory (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical logical)
    (original : WordHashCommonROMInstall.ImageLoaded dataWidth budget (memory logical) 0 WordHashCommonROMInstall.nativeCode) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget physical 0 WordHashCommonROMInstall.nativeCode := by
  apply image_transport dataWidth physical logical represented 0 _ _ original
  have arithmetic (n capacity : Nat) (eqv : n+1=capacity) : 0+n≤capacity := by omega
  exact arithmetic _ _ WordHashCommonROMInstall.nativeCode_length

theorem restore_ready (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical.core.memory logical)
    (typed : WordHashCommonRAM.Typed (layout dataWidth budget))
    (original : WordHashCommonRAM.Rep (layout dataWidth budget) (memory logical) typed)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth logical.current.control.bank.bank.backend) :
    let restored:=(WordHashCommonMetadataMachine.execute (WordHashCommonBackendCPURestore.program dataWidth) physical).1
    WordHashCommonRAM.Rep (layout dataWidth budget) restored.core.memory typed ∧
    restored.base=word (width (layout dataWidth budget)) (2^dataWidth) ∧
    restored.mask=word (width (layout dataWidth budget)) (2^dataWidth-1) ∧
    WordHashCommonROMDirectoryIndex.Loaded dataWidth restored.core.memory ∧
    WordHashCommonROMInstall.ImageLoaded dataWidth budget restored.core.memory 0 WordHashCommonROMInstall.nativeCode := by
  rw [WordHashCommonBackendCPURestore.restored_structure dataWidth physical logical represented]
  exact ⟨typed_transport dataWidth physical.core.memory logical represented typed original,cache.1,cache.2.1,
    directory_transport dataWidth physical.core.memory logical represented cache.2.2.1,
    rom_transport dataWidth physical.core.memory logical represented cache.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUCache
