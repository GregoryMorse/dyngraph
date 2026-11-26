module
public import WordHashCommonBackendCPUShiftCaller
public import WordHashCommonBackendStackCode

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUStackOps
open WordHashLookupPacket (word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift register)
open WordHashCommonBackendCPUPrimitive (ordinary metadataRegister)
open WordHashCommonBackendCPUSetupLowering (Lowered)
open WordHashCommonBackendCPUInstructions (Outside Rep)
open WordHashCommonBackendRepresentation (Cache)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity

def loadCode (dataWidth : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (.instruction (.move (ordinary .x) (register (.extra .address))))
    (.sequence (.instruction (.load (ordinary .y) (ordinary .x)))
      (.instruction (.move (register (.extra .value)) (ordinary .y))))

def storeCode (dataWidth : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (.instruction (.move (ordinary .x) (register (.extra .address))))
    (.sequence (.instruction (.move (ordinary .y) (register (.extra .value))))
      (.instruction (.store (ordinary .x) (ordinary .y))))

def bumpCode (dataWidth : Nat) (up : Bool) (destination : WordHashCommonBackendMachine.Field) :
    WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (.instruction (.move (ordinary .x) (register (.extra destination))))
    (.sequence (.instruction (.literal (ordinary .z) (word (width (layout dataWidth budget)) 1)))
      (.sequence (.instruction (.binary (if up then .add else .subtract) (ordinary .x) (ordinary .x) (ordinary .z)))
        (.sequence (.instruction (.move (ordinary .z) (metadataRegister .mask)))
          (.sequence (.instruction (.binary .bitAnd (ordinary .x) (ordinary .x) (ordinary .z)))
            (.instruction (.move (register (.extra destination)) (ordinary .x)))))))

def atomCode (dataWidth : Nat) : (instruction : WordHashStackPrimitive.Atom) →
    WordHashCommonBackendStackCode.AtomSupported instruction → WordHashCommonBackendCPUProgram.Program dataWidth
  | .source operand,_ => WordHashCommonBackendCPUActionSetup.sourceCode dataWidth operand
  | .sp,_ => WordHashCommonBackendCPUActionSetup.copyCode dataWidth .sp .address
  | .store,_ => storeCode dataWidth
  | .increment,_ => bumpCode dataWidth true .address
  | .decrement,_ => bumpCode dataWidth false .address
  | .assignSP,_ => WordHashCommonBackendCPUActionSetup.copyCode dataWidth .address .sp
  | .load,_ => loadCode dataWidth
  | .save field,_ => WordHashCommonBackendCPUActionSetup.copyCode dataWidth .value (.saved field)
  | .register location,_ => WordHashCommonBackendCPUActionSetup.writeCode dataWidth location
  | .cursor,_ => WordHashCommonBackendCPUActionSetup.copyCode dataWidth .value .cursor
  | .decrementValue,_ => bumpCode dataWidth false .value
  | .wordBlock _,impossible => False.elim impossible

theorem field_outside (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (field : WordHashCommonBackendMachine.Field) : Outside dataWidth ((backend dataWidth logical).extra field) := by
  rw [original.fields field]
  exact WordHashCommonBackendCPUInstructions.old_region_outside dataWidth .heap _ (WordHashCommonRAM.data_within _ _)

theorem load_lowered (dataWidth : Nat) : Lowered dataWidth (WordHashCommonBackendActions.load dataWidth) (loadCode dataWidth) :=
  .sequence (.read .address .x) (.sequence (.core _) (.capture .value .y))

theorem store_lowered (dataWidth : Nat) : Lowered dataWidth (WordHashCommonBackendActions.store dataWidth) (storeCode dataWidth) :=
  .sequence (.read .address .x) (.sequence (.read .value .y) (.core _))

theorem bump_lowered (dataWidth : Nat) (up : Bool) (destination : WordHashCommonBackendMachine.Field) :
    Lowered dataWidth (WordHashCommonBackendActions.bump dataWidth up destination) (bumpCode dataWidth up destination) :=
  .sequence (.read destination .x) (.sequence (.core _) (.sequence (.core _)
    (.sequence (.core _) (.sequence (.core _) (.capture destination .x)))))

theorem load_safe (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference) :
    WordHashCommonBackendCPUProgram.Safe (loadCode dataWidth) logical := by
  refine ⟨True.intro,?_,True.intro⟩
  change Outside dataWidth ((backend dataWidth logical).extra .address)
  exact field_outside dataWidth logical reference original .address

theorem store_safe (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference) :
    WordHashCommonBackendCPUProgram.Safe (storeCode dataWidth) logical := by
  refine ⟨True.intro,True.intro,?_⟩
  change Outside dataWidth ((backend dataWidth logical).extra .address)
  exact field_outside dataWidth logical reference original .address

theorem bump_safe (dataWidth : Nat) (up : Bool) (destination : WordHashCommonBackendMachine.Field)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :
    WordHashCommonBackendCPUProgram.Safe (bumpCode dataWidth up destination) logical :=
  ⟨True.intro,True.intro,True.intro,True.intro,True.intro,True.intro⟩

theorem atom_lowered (dataWidth : Nat) (instruction : WordHashStackPrimitive.Atom)
    (supported : WordHashCommonBackendStackCode.AtomSupported instruction) :
    Lowered dataWidth (WordHashCommonBackendStackCode.compileAtom dataWidth instruction supported) (atomCode dataWidth instruction supported) := by
  cases instruction with
  | source operand => exact WordHashCommonBackendCPUActionSetup.source_lowered dataWidth operand
  | sp => exact WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .sp .address
  | assignSP => exact WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .address .sp
  | save field => exact WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .value (.saved field)
  | cursor => exact WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .value .cursor
  | store => exact store_lowered dataWidth
  | load => exact load_lowered dataWidth
  | register location => exact WordHashCommonBackendCPUActionSetup.write_lowered dataWidth location
  | increment => exact bump_lowered dataWidth true .address
  | decrement => exact bump_lowered dataWidth false .address
  | decrementValue => exact bump_lowered dataWidth false .value
  | wordBlock code => exact False.elim supported

theorem atom_safe (dataWidth : Nat) (instruction : WordHashStackPrimitive.Atom)
    (supported : WordHashCommonBackendStackCode.AtomSupported instruction)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (atomCode dataWidth instruction supported) logical := by
  cases instruction with
  | source operand => exact WordHashCommonBackendCPUActionSetup.source_safe dataWidth operand logical cache
  | sp => exact WordHashCommonBackendCPUActionSetup.copy_safe dataWidth .sp .address logical
  | assignSP => exact WordHashCommonBackendCPUActionSetup.copy_safe dataWidth .address .sp logical
  | save field => exact WordHashCommonBackendCPUActionSetup.copy_safe dataWidth .value (.saved field) logical
  | cursor => exact WordHashCommonBackendCPUActionSetup.copy_safe dataWidth .value .cursor logical
  | store => exact store_safe dataWidth logical reference original
  | load => exact load_safe dataWidth logical reference original
  | register location => exact WordHashCommonBackendCPUActionSetup.write_safe dataWidth location logical cache
  | increment => exact bump_safe dataWidth true .address logical
  | decrement => exact bump_safe dataWidth false .address logical
  | decrementValue => exact bump_safe dataWidth false .value logical
  | wordBlock code => exact False.elim supported

theorem atom_correct_cost (dataWidth : Nat) (instruction : WordHashStackPrimitive.Atom)
    (supported : WordHashCommonBackendStackCode.AtomSupported instruction)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackCode.compileAtom dataWidth instruction supported)) physical).1.core.memory
      (lift dataWidth logical (WordHashCommonBackendMachine.execute
        (WordHashCommonBackendStackCode.compileAtom dataWidth instruction supported) (backend dataWidth logical)).1) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackCode.compileAtom dataWidth instruction supported)) physical).2≤56 := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (atom_lowered dataWidth instruction supported)
    physical logical represented (atom_safe dataWidth instruction supported logical reference original cache)
  have bound:=WordHashCommonBackendStackCode.atom_count dataWidth instruction supported (backend dataWidth logical)
  exact ⟨actual.1,Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 bound)⟩

theorem atom_reference (dataWidth : Nat) (instruction : WordHashStackPrimitive.Atom)
    (supported : WordHashCommonBackendStackCode.AtomSupported instruction)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (reference : WordHashStackPrimitive.Machine dataWidth)
    (original : WordHashCommonBackendRepresentation.Rep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredReference.Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackCode.compileAtom dataWidth instruction supported)) physical).1.core.memory
      (WordHashStackPrimitive.atom instruction reference) ∧
    Cache dataWidth (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendStackCode.compileAtom dataWidth instruction supported) (backend dataWidth logical)).1 ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackCode.compileAtom dataWidth instruction supported)) physical).2≤56 := by
  have actual:=atom_correct_cost dataWidth instruction supported physical logical represented reference original cache
  have spec:=WordHashCommonBackendStackCode.atom_refines dataWidth instruction supported (backend dataWidth logical) reference original cache
  exact ⟨WordHashCommonBackendCPUStoredReference.transport dataWidth _
    (lift dataWidth logical (WordHashCommonBackendMachine.execute
      (WordHashCommonBackendStackCode.compileAtom dataWidth instruction supported) (backend dataWidth logical)).1) actual.1 _ spec.1,spec.2,actual.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUStackOps
