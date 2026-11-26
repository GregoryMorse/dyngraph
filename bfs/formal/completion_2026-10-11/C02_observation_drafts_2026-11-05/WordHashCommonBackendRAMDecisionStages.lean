module
public import WordHashCommonBackendRAMWordCapture
public import WordHashCommonBackendRAMWordBranch

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMDecisionStages
open WordHashCommonBackendRAMOutputMachine (State Registers)
open WordHashCommonBackendRAMOutputProgram (Code profile)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashInteriorUnlinkCost (Source)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUOwnedArithmetic.run WordHashCommonBackendCPUOwnedArithmetic.charge
  WordHashCommonBackendCPUOwnedGuard.run WordHashCommonBackendCPUOwnedGuard.charge

def guardCode (dataWidth : Nat) (left right : Source) : WordHashCommonBackendCPUTarget.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendCPUPairGuard.program dataWidth left right))
    (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
      (WordHashCommonBackendCPUPrimitive.ordinary .x) (WordHashCommonBackendCPUPrimitive.ordinary .y)))

def chooseProfile (dataWidth : Nat) (yes no : Code dataWidth) (registers : Registers dataWidth)
    (tested : WordHashCommonMetadataMachine.State (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget)×Bool)
    (spent : Nat) :=
  let tail:=if tested.2 then profile yes ⟨tested.1,registers⟩ else profile no ⟨tested.1,registers⟩
  (tail.1,spent+tail.2)

theorem arithmetic_profile (dataWidth : Nat) (op : WordHashCommonBackendRegisterArithmetic.Op)
    (next : Code dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth) :
    profile (.cpu (WordHashCommonBackendCPUArithmeticCode.program dataWidth op) next) ⟨state.val,registers⟩=
      let tail:=profile next ⟨(WordHashCommonBackendCPUOwnedArithmetic.run dataWidth op state valid).val,registers⟩
      (tail.1,WordHashCommonBackendCPUOwnedArithmetic.charge dataWidth op state+tail.2) := by
  have chargeEq : (fun current : Live dataWidth=>(WordHashCommonBackendCPUTarget.execute
      (WordHashCommonBackendCPUArithmeticCode.program dataWidth op) current.val).2)=
      WordHashCommonBackendCPUOwnedArithmetic.charge dataWidth op := by
    unfold WordHashCommonBackendCPUOwnedArithmetic.charge WordHashCommonBackendCPUOwnedArithmetic.profile
    rfl
  rw [←chargeEq]
  simp only [profile,WordHashCommonBackendCPUOwnedArithmetic.run,
    WordHashCommonBackendCPUOwnedArithmetic.raw,←WordHashCommonBackendCPUTargetRuntime.erasure]

theorem guard_template (dataWidth : Nat) (program : WordHashCommonBackendCPUTarget.Program dataWidth)
    (comparison : WordHashCommonPrimitive.Comparison) (yes no : Code dataWidth) (state : State dataWidth) :
    profile (.cpu program (.branch comparison .y .z yes no)) state=
      chooseProfile dataWidth yes no state.output
        (WordHashCommonBackendRAMWordBranch.observe dataWidth program comparison state.cpu).1
        (WordHashCommonBackendRAMWordBranch.observe dataWidth program comparison state.cpu).2 := by
  simp only [profile,chooseProfile,WordHashCommonBackendRAMWordBranch.observe]
  split <;> simp_all only [Nat.add_assoc,ite_true,Bool.false_eq_true,ite_false]

theorem guard_observe (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (state : Live dataWidth) :
    WordHashCommonBackendRAMWordBranch.observe dataWidth (guardCode dataWidth left right) comparison state.val=
      (((WordHashCommonBackendCPUOwnedGuard.run dataWidth left right comparison state).1.val,
        (WordHashCommonBackendCPUOwnedGuard.run dataWidth left right comparison state).2),
        WordHashCommonBackendCPUOwnedGuard.charge dataWidth left right comparison state) := by
  unfold WordHashCommonBackendCPUOwnedGuard.run WordHashCommonBackendCPUOwnedGuard.charge
    WordHashCommonBackendCPUPairGuard.run WordHashCommonBackendCPUPairGuard.charge
  apply Prod.ext
  · change (WordHashCommonBackendCPUPairGuard.profile dataWidth left right comparison state.val).1=
      WordHashCommonBackendCPUPairGuard.raw dataWidth left right comparison state.val
    exact WordHashCommonBackendCPUPairGuard.erasure dataWidth left right comparison state.val
  · rfl

theorem guard_profile (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (yes no : Code dataWidth) (state : Live dataWidth) (registers : Registers dataWidth) :
    profile (.cpu (guardCode dataWidth left right) (.branch comparison .y .z yes no)) ⟨state.val,registers⟩=
      chooseProfile dataWidth yes no registers
        ((WordHashCommonBackendCPUOwnedGuard.run dataWidth left right comparison state).1.val,
          (WordHashCommonBackendCPUOwnedGuard.run dataWidth left right comparison state).2)
        (WordHashCommonBackendCPUOwnedGuard.charge dataWidth left right comparison state) := by
  have unpack {A R : Type} (f : A→Nat→R) (measured : A×Nat) (value : A) (spent : Nat)
      (same : measured=(value,spent)) : f measured.1 measured.2=f value spent := by
    rw [same]
  exact (guard_template dataWidth (guardCode dataWidth left right) comparison yes no ⟨state.val,registers⟩).trans
    (unpack (chooseProfile dataWidth yes no registers) _ _ _ (guard_observe dataWidth left right comparison state))

end DynamicLexBFS.WordHashCommonBackendRAMDecisionStages
