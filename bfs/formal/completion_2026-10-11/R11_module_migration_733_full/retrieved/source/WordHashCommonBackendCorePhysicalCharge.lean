module
public import WordHashCommonBackendCoreBodyPhysicalCharge
public import WordHashCommonBackendOwnedCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCorePhysicalCharge
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendOwnedMigrating (Edit)
attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashPhysicalCoreCost.bodyProfile WordHashPhysicalFrameCost.normalizeProfile

def profile {width : Nat} (base : Word width) (edit : Edit)
    (physical : WordHashPhysicalStack.State width) :=
  let input:=WordHashCommonBackendIncomingBuild.input physical
  WordHashPhysicalCoreCost.executeProfile base.val input.limit input.frame input.packet
    (WordHashCommonBackendOwnedCoreBody.logicalEdit edit input) physical

def factor : Nat := WordHashCommonBackendCoreBodyPhysicalCharge.factor+
  WordHashCommonBackendOwnedNormalizeEntry.bound

theorem body_profile {width : Nat} (base : Word width) (edit : Edit)
    (physical : WordHashPhysicalStack.State width) :
    WordHashCommonBackendCoreBodyPhysicalCharge.profile base edit
      (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core=
    let input:=WordHashCommonBackendIncomingBuild.input physical
    let normalized:=WordHashPhysicalFrameCost.normalizeProfile input.frame physical
    WordHashPhysicalCoreCost.bodyProfile base.val input.limit normalized.1.frame input.packet
      (WordHashCommonBackendOwnedCoreBody.logicalEdit edit input) normalized.1.core := by
  have keep:=WordHashCommonBackendOwnedNormalizeEntry.output_preserves_operands _ physical
  dsimp only [WordHashCommonBackendCoreBodyPhysicalCharge.profile]
  rw [WordHashPhysicalFrameCost.normalize_erasure]
  change WordHashPhysicalCoreCost.bodyProfile base.val
      (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical).limit
      (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical).frame
      (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical).packet
      (WordHashCommonBackendOwnedCoreBody.logicalEdit edit (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical))
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core=
    WordHashPhysicalCoreCost.bodyProfile base.val (WordHashCommonBackendIncomingBuild.input physical).limit
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).frame
      (WordHashCommonBackendIncomingBuild.input physical).packet
      (WordHashCommonBackendOwnedCoreBody.logicalEdit edit (WordHashCommonBackendIncomingBuild.input physical))
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core
  rw [keep.1,keep.2.1,WordHashCommonBackendOwnedNormalizeEntry.output_frame]
  cases edit <;> simp only [WordHashCommonBackendOwnedCoreBody.logicalEdit,keep.2.2.2.1,keep.2.2.2.2]

theorem body_included {width : Nat} (base : Word width) (edit : Edit)
    (physical : WordHashPhysicalStack.State width) :
    (WordHashCommonBackendCoreBodyPhysicalCharge.profile base edit
      (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core).2≤(profile base edit physical).2 := by
  rw [body_profile]
  dsimp only [profile,WordHashPhysicalCoreCost.executeProfile]
  omega

theorem profile_positive {width : Nat} (base : Word width) (edit : Edit)
    (physical : WordHashPhysicalStack.State width) : 1≤(profile base edit physical).2 := by
  dsimp only [profile,WordHashPhysicalCoreCost.executeProfile]
  omega

theorem charge {width : Nat} (base : Word width) (edit : Edit) (hword : 7<2^width)
    (physical : WordHashPhysicalStack.State width) :
    WordHashCommonBackendOwnedCore.charge base edit physical≤factor*(profile base edit physical).2 := by
  have child:=WordHashCommonBackendCoreBodyPhysicalCharge.charge base edit hword
    (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)
    (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core
  have scaled:=Nat.le_trans child
    (Nat.mul_le_mul_left WordHashCommonBackendCoreBodyPhysicalCharge.factor (body_included base edit physical))
  have fixedPart : WordHashCommonBackendOwnedNormalizeEntry.bound≤
      WordHashCommonBackendOwnedNormalizeEntry.bound*(profile base edit physical).2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left WordHashCommonBackendOwnedNormalizeEntry.bound
      (profile_positive base edit physical)
  unfold factor WordHashCommonBackendOwnedCore.charge
  rw [Nat.add_mul]
  omega

theorem native_run_charge (width : Nat) (base : Word width) (edit : Edit) (state : State width)
    (ready : WordHashCommonBackendCore.Ready width state.current.control.bank.bank.backend)
    (hword : 7<2^width) (physical : WordHashPhysicalStack.State width)
    (h : CoreRep width state.current.control.bank.bank.backend physical)
    (cache : Cache width state.current.control.bank.bank.backend) :
    (WordHashCommonBackendOwnedCore.run width base edit state ready hword).2≤factor*(profile base edit physical).2 := by
  have actual:=WordHashCommonBackendOwnedCore.run_correct_cost width base edit state ready hword physical h cache
  exact Nat.le_trans actual.charged (charge base edit hword physical)
end DynamicLexBFS.WordHashCommonBackendCorePhysicalCharge
