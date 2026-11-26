module
public import WordHashCommonBackendCPUFrameReturn
public import WordHashCommonBackendOwnedPreparationTest

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUComputedGuard
open WordHashInteriorUnlinkCost (Source)
open WordHashCallerIR (Location)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def valueCode (dataWidth : Nat) (subtract : Bool) (left : Source) (right : Location) :=
  WordHashCommonBackendCPUProgram.Program.sequence (WordHashCommonBackendCPUOperands.code dataWidth left right)
    (WordHashCommonBackendCPUHashCaller.binarySuffixCode dataWidth subtract)

def body (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) : WordHashCommonBackendMachine.Program dataWidth :=
  .sequence (WordHashCommonBackendBinaryGuard.valueCode dataWidth subtract left right)
    (.sequence (WordHashCommonBackendActions.copy dataWidth .value .address)
      (.sequence (WordHashCommonBackendActions.source dataWidth other) (WordHashCommonBackendPairGuard.operands dataWidth)))

def code (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (valueCode dataWidth subtract left right)
    (.sequence (WordHashCommonBackendCPUActionSetup.copyCode dataWidth .value .address)
      (.sequence (WordHashCommonBackendCPUActionSetup.sourceCode dataWidth other) (WordHashCommonBackendCPUOperandPair.operandsCode dataWidth)))

def after (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) (view : State dataWidth) :=
  lift dataWidth view (WordHashCommonBackendMachine.execute (body dataWidth subtract other left right) (backend dataWidth view)).1

theorem value_lowered (dataWidth : Nat) (subtract : Bool) (left : Source) (right : Location) :
    WordHashCommonBackendCPUSetupLowering.Lowered dataWidth (WordHashCommonBackendBinaryGuard.valueCode dataWidth subtract left right) (valueCode dataWidth subtract left right) :=
  .sequence (WordHashCommonBackendCPUOperands.lowered dataWidth left right) (WordHashCommonBackendCPUHashCaller.suffix_lowered dataWidth subtract)

theorem lowered (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) :
    WordHashCommonBackendCPUSetupLowering.Lowered dataWidth (body dataWidth subtract other left right) (code dataWidth subtract other left right) :=
  .sequence (value_lowered dataWidth subtract left right)
    (.sequence (WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .value .address)
      (.sequence (WordHashCommonBackendCPUActionSetup.source_lowered dataWidth other) (WordHashCommonBackendCPUOperandPair.operands_lowered dataWidth)))

theorem safe (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) (view : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) physical)
    (cache : Cache dataWidth (backend dataWidth view)) : WordHashCommonBackendCPUProgram.Safe (code dataWidth subtract other left right) view := by
  obtain ⟨address,value,full⟩:=core
  have calculated:=WordHashCommonBackendBinaryGuard.value_refines dataWidth subtract left right (backend dataWidth view) ⟨physical,address,value⟩ full cache
  have copied:=WordHashCommonBackendAtomic.copy_refines dataWidth .value .address _ _ calculated.1 calculated.2
  let first:=(WordHashCommonBackendCPUProgram.logical (valueCode dataWidth subtract left right) view).1
  let second:=(WordHashCommonBackendCPUProgram.logical (WordHashCommonBackendCPUActionSetup.copyCode dataWidth .value .address) first).1
  have valueEffect:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth (value_lowered dataWidth subtract left right) view
  have copyEffect:=WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth (WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .value .address) first
  have firstBackend : backend dataWidth first=(WordHashCommonBackendMachine.execute (WordHashCommonBackendBinaryGuard.valueCode dataWidth subtract left right) (backend dataWidth view)).1 := by
    change backend dataWidth (WordHashCommonBackendCPUProgram.logical (valueCode dataWidth subtract left right) view).1=_
    rw [valueEffect.1,WordHashCommonBackendCPUSetupLowering.backend_lift]
  have secondCache : Cache dataWidth (backend dataWidth second) := by
    change Cache dataWidth (backend dataWidth (WordHashCommonBackendCPUProgram.logical (WordHashCommonBackendCPUActionSetup.copyCode dataWidth .value .address) first).1)
    rw [copyEffect.1,WordHashCommonBackendCPUSetupLowering.backend_lift,firstBackend]
    exact copied.2
  exact ⟨⟨WordHashCommonBackendCPUOperands.safe dataWidth left right view ⟨physical,address,value⟩ full cache,
      WordHashCommonBackendCPUHashCaller.suffix_safe dataWidth subtract _⟩,
    WordHashCommonBackendCPUActionSetup.copy_safe dataWidth .value .address first,
    WordHashCommonBackendCPUActionSetup.source_safe dataWidth other second secondCache,WordHashCommonBackendCPUOperandPair.operands_safe dataWidth _⟩

theorem body_count (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) (view : WordHashCommonBackendMachine.State dataWidth) :
    (WordHashCommonBackendMachine.execute (body dataWidth subtract other left right) view).2≤24 := by
  let product:=(WordHashCommonBackendMachine.execute (WordHashCommonBackendBinaryGuard.valueCode dataWidth subtract left right) view).1
  let copied:=(WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.copy dataWidth .value .address) product).1
  let loaded:=(WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.source dataWidth other) copied).1
  have a:=WordHashCommonBackendBinaryGuard.value_count dataWidth subtract left right view
  have b:=WordHashCommonBackendActions.copy_count dataWidth .value .address product
  have c:=WordHashCommonBackendAtomic.source_count dataWidth other copied
  have d:=WordHashCommonBackendPairGuard.operands_count dataWidth loaded
  have scalar (a b c d : Nat) (ha : a≤15) (hb : b=2) (hc : c≤5) (hd : d=2) : a+(b+(c+d))≤24 := by as_aux_lemma => omega
  exact scalar _ _ _ _ a b c d

def profile (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) (comparison : WordHashCommonPrimitive.Comparison)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :=
  let prepared:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (body dataWidth subtract other left right)) physical
  let staged:=WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
    (WordHashCommonBackendCPUPrimitive.ordinary .y) (WordHashCommonBackendCPUPrimitive.ordinary .x))) prepared.1
  ((staged.1,WordHashCommonPrimitive.compare comparison (staged.1.core.registers .y) (staged.1.core.registers .z)),prepared.2+staged.2+1)

def raw (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) (comparison : WordHashCommonPrimitive.Comparison)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :=
  let prepared:=WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile (body dataWidth subtract other left right)) physical
  let staged:=WordHashCommonBackendCPUTargetRuntime.run (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
    (WordHashCommonBackendCPUPrimitive.ordinary .y) (WordHashCommonBackendCPUPrimitive.ordinary .x))) prepared
  (staged,WordHashCommonPrimitive.compare comparison (staged.core.registers .y) (staged.core.registers .z))

theorem profile_ready (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) (comparison : WordHashCommonPrimitive.Comparison)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (view : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth physical.core.memory view) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) reference)
    (cache : Cache dataWidth (backend dataWidth view)) :
    Rep dataWidth (profile dataWidth subtract other left right comparison physical).1.1.core.memory (after dataWidth subtract other left right view) ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth subtract other left right view)) reference ∧
      Cache dataWidth (backend dataWidth (after dataWidth subtract other left right view)) ∧
      (profile dataWidth subtract other left right comparison physical).1.2=WordHashCommonBackendGuard.reference comparison
        (WordHashCommonBackendPairGuard.meaning other reference)
        (WordHashCommonBackendBinary.calculate subtract (WordHashCommonBackendPairGuard.meaning left reference) (reference.store.registers right)) ∧
      (profile dataWidth subtract other left right comparison physical).2≤197 := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (lowered dataWidth subtract other left right) physical view bank (safe dataWidth subtract other left right view reference core cache)
  have specification:=WordHashCommonBackendBinaryGuard.profile_refines dataWidth subtract other left right comparison (backend dataWidth view) reference core cache
  have staged:=WordHashCommonBackendCPUTarget.branch_prefix dataWidth comparison .y .x
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (body dataWidth subtract other left right)) physical).1
    (after dataWidth subtract other left right view) actual.1
  have stored : Rep dataWidth (profile dataWidth subtract other left right comparison physical).1.1.core.memory (after dataWidth subtract other left right view) := by
    dsimp only [profile]
    rw [staged.1]
    exact actual.1
  refine ⟨stored,?_,?_,?_,?_⟩
  · exact specification.1
  · exact specification.2.1
  · change WordHashCommonPrimitive.compare comparison _ _=_
    rw [staged.2.2,after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact specification.2.2.1
  · change (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (body dataWidth subtract other left right)) physical).2+_+1≤197
    rw [staged.2.1]
    have bounded:=Nat.le_trans actual.2 (Nat.mul_le_mul_left 8 (body_count dataWidth subtract other left right (backend dataWidth view)))
    omega

theorem erasure (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) (comparison : WordHashCommonPrimitive.Comparison)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (profile dataWidth subtract other left right comparison physical).1=raw dataWidth subtract other left right comparison physical := by
  simp only [profile,raw,WordHashCommonBackendCPUTargetRuntime.erasure]

theorem ready_state (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) (comparison : WordHashCommonPrimitive.Comparison) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth subtract other left right comparison state.val).1 := by
  obtain ⟨view,reference,bank,core,cache⟩:=state.property
  have actual:=profile_ready dataWidth subtract other left right comparison state.val view reference bank core cache
  rw [erasure] at actual
  exact ⟨after dataWidth subtract other left right view,reference,actual.1,actual.2.1,actual.2.2.1⟩

def run (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) (comparison : WordHashCommonPrimitive.Comparison) (state : Live dataWidth) : Live dataWidth × Bool :=
  (⟨(raw dataWidth subtract other left right comparison state.val).1,ready_state dataWidth subtract other left right comparison state⟩,
    (raw dataWidth subtract other left right comparison state.val).2)

def charge (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) (comparison : WordHashCommonPrimitive.Comparison) (state : Live dataWidth) :=
  (profile dataWidth subtract other left right comparison state.val).2

theorem correct_cost (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) (comparison : WordHashCommonPrimitive.Comparison) (state : Live dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth subtract other left right comparison state).1 input physical ∧
      (run dataWidth subtract other left right comparison state).2=WordHashCommonBackendGuard.reference comparison
        (WordHashCommonBackendPairGuard.meaning other physical.core)
        (WordHashCommonBackendBinary.calculate subtract (WordHashCommonBackendPairGuard.meaning left physical.core) (physical.core.store.registers right)) ∧
      charge dataWidth subtract other left right comparison state≤197 := by
  have actual:=profile_ready dataWidth subtract other left right comparison state.val view physical.core bank control.1 cache
  rw [erasure] at actual
  have stable : WordHashCommonBackendCPUUnlinkLeaves.Stable dataWidth view (after dataWidth subtract other left right view) := rfl
  exact ⟨WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ view _ input physical physical.core control owned actual.1 actual.2.1 actual.2.2.1 stable,actual.2.2.2.1,actual.2.2.2.2⟩

theorem valid_after (dataWidth : Nat) (subtract : Bool) (other left : Source) (right : Location) (comparison : WordHashCommonPrimitive.Comparison)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth subtract other left right comparison state).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical
    (correct_cost dataWidth subtract other left right comparison state view input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUComputedGuard
