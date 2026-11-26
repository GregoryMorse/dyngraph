module
public import WordHashCommonBackendCPUMetadata

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPURestore
open WordHashLookupPacket (Word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State Program execute)
open WordHashCommonPrimitive (Register)
open WordHashCommonBackendCPUPrimitive (metadataRegister ordinary project)
open WordHashCommonBackendCPULenses (metaGet)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def cell (dataWidth : Nat) (register : Register) : Word (width (layout dataWidth budget)) :=
  WordHashCommonBackendCPUStorage.address dataWidth (ordinary register)

def maskCell (dataWidth : Nat) : Word (width (layout dataWidth budget)) :=
  WordHashCommonBackendCPUStorage.address dataWidth (metadataRegister .mask)

def pullBase (dataWidth : Nat) : Program (layout dataWidth budget) :=
  .sequence (.core (WordHashCommonPrimitive.block [
    .literal .x (WordHashCommonBackendCPUStorage.address dataWidth (metadataRegister .base)),.load .y .x])) (.captureBase .y)

def pullMask (dataWidth : Nat) : Program (layout dataWidth budget) :=
  .sequence (.core (WordHashCommonPrimitive.block [.literal .x (maskCell dataWidth),.load .y .x])) (.captureMask .y)

def pullOrdinary (dataWidth : Nat) (register : Register) : Program (layout dataWidth budget) :=
  .core (WordHashCommonPrimitive.block [.literal .x (cell dataWidth register),.load register .x])

def pulls (dataWidth : Nat) : List Register → Program (layout dataWidth budget)
  | [] => .core .skip
  | register::rest => .sequence (pullOrdinary dataWidth register) (pulls dataWidth rest)

def order : List Register := [.pc,.tag,.a,.b,.c,.d,.next,.y,.z,.fuel,.x]

def program (dataWidth : Nat) : Program (layout dataWidth budget) :=
  .sequence (pullBase dataWidth) (.sequence (pullMask dataWidth) (pulls dataWidth order))

theorem mask_memory (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (execute (pullMask dataWidth) state).1.core.memory=state.core.memory := rfl

theorem mask_value (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (execute (pullMask dataWidth) state).1.mask=state.core.memory (maskCell dataWidth) := rfl

theorem mask_base (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (execute (pullMask dataWidth) state).1.base=state.base := rfl

theorem mask_count (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (execute (pullMask dataWidth) state).2.length=3 := rfl

theorem metadata_injective : Function.Injective metadataRegister := by
  intro left right same
  simpa only [metadataRegister,WordHashCommonBackendOwnedCaller.CPURegister.existing.injEq,
    WordHashCommonBackendControlLimit.CPURegister.existing.injEq,WordHashCommonBackendControlState.CPURegister.existing.injEq,
    WordHashCommonBackendBankDepth.CPURegister.existing.injEq,WordHashCommonBackendIngress.CPURegister.existing.injEq,
    WordHashCommonBackendMachine.CPURegister.existing.injEq] using same

theorem cell_injective (dataWidth : Nat) : Function.Injective (cell dataWidth) := by
  intro left right same
  have tags:=metadata_injective (WordHashCommonBackendCPUStorage.address_injective dataWidth same)
  exact WordHashCommonMetadataMachine.PrivateRegister.ordinary.inj tags

theorem mask_ne_cell (dataWidth : Nat) (register : Register) : maskCell dataWidth≠cell dataWidth register := by
  intro same
  have tags:=metadata_injective (WordHashCommonBackendCPUStorage.address_injective dataWidth same)
  cases tags

theorem program_memory (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (execute (program dataWidth) state).1.core.memory=state.core.memory := by
  have sequenceState (first second : Program (layout dataWidth budget)) (native : State (layout dataWidth budget)) :
      (execute (.sequence first second) native).1=(execute second (execute first native).1).1 := rfl
  have baseMemory (native : State (layout dataWidth budget)) :
      (execute (pullBase dataWidth) native).1.core.memory=native.core.memory := rfl
  have oneMemory (register : Register) (native : State (layout dataWidth budget)) :
      (execute (pullOrdinary dataWidth register) native).1.core.memory=native.core.memory := rfl
  have manyMemory (registers : List Register) (native : State (layout dataWidth budget)) :
      (execute (pulls dataWidth registers) native).1.core.memory=native.core.memory := by
    induction registers generalizing native with
    | nil => rfl
    | cons register rest ih =>
      change (execute (pulls dataWidth rest) (execute (pullOrdinary dataWidth register) native).1).1.core.memory=native.core.memory
      exact (ih _).trans (oneMemory register native)
  unfold program
  rw [sequenceState,sequenceState,manyMemory,mask_memory,baseMemory]

theorem program_count (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (execute (program dataWidth) state).2.length=28 := rfl

theorem program_read (dataWidth : Nat) (state : State (layout dataWidth budget))
    (register : WordHashCommonMetadataMachine.PrivateRegister) :
    metaGet (execute (program dataWidth) state).1 register=
      state.core.memory (WordHashCommonBackendCPUStorage.address dataWidth (metadataRegister register)) := by
  cases register with
  | ordinary register => cases register <;> rfl
  | base | mask => rfl

theorem metadata_ext {cfg : Layout} (left right : State cfg)
    (memorySame : left.core.memory=right.core.memory) (reads : ∀ register,metaGet left register=metaGet right register) : left=right := by
  rcases left with ⟨⟨leftMemory,leftRegisters⟩,leftBase,leftMask⟩
  rcases right with ⟨⟨rightMemory,rightRegisters⟩,rightBase,rightMask⟩
  have baseSame : leftBase=rightBase := reads .base
  have maskSame : leftMask=rightMask := reads .mask
  have registersSame : leftRegisters=rightRegisters := funext (fun register=>reads (.ordinary register))
  cases memorySame
  cases registersSame
  cases baseSame
  cases maskSame
  rfl

theorem restored_structure (dataWidth : Nat) (state : State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : WordHashCommonBackendCPUInstructions.Rep dataWidth state.core.memory logical) :
    (execute (program dataWidth) state).1=
      {(project logical) with core:={(project logical).core with memory:=state.core.memory}} := by
  apply metadata_ext
  · exact program_memory dataWidth state
  · intro register
    have values:=(program_read dataWidth state register).trans
      ((represented.bank (metadataRegister register)).trans (WordHashCommonBackendCPUPrimitive.get_metadata logical register))
    cases register <;> exact values

theorem restored_rep (dataWidth : Nat) (state : State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : WordHashCommonBackendCPUInstructions.Rep dataWidth state.core.memory logical) :
    WordHashCommonBackendCPUInstructions.Rep dataWidth (execute (program dataWidth) state).1.core.memory logical := by
  rw [program_memory]
  exact represented

end DynamicLexBFS.WordHashCommonBackendCPURestore
