module
public import WordHashCommonBackendLookupPhysicalCharge
public import WordHashCommonBackendBankPutCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendPutPhysicalCharge
open WordHashLookupPacket (Word)
open WordHashPhysicalStack (State)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendLookup.factor
  WordHashPhysicalMutationCost.callerProfile WordHashPhysicalLoopCost.queryProfile
  WordHashPhysicalMutationCost.overwriteProfile

def fixed : Nat := 6*WordHashCommonROMNativeCall.allowance+75+
  56*(WordHashInteriorKernelCost.putInputsCode.length+WordHashInteriorKernelCost.overwriteInputsCode.length)

def factor : Nat := fixed+WordHashCommonBackendLookup.factor*WordHashCommonBackendLookupPhysicalCharge.factor

theorem fixed_bounds :
    5*WordHashCommonROMNativeCall.allowance+60+56*WordHashInteriorKernelCost.putInputsCode.length≤fixed ∧
    3*WordHashCommonROMNativeCall.allowance+60≤fixed ∧
    6*WordHashCommonROMNativeCall.allowance+75+56*WordHashInteriorKernelCost.overwriteInputsCode.length≤fixed ∧
    1≤fixed := by
  unfold fixed
  omega

theorem factor_bounds : fixed≤factor ∧
    WordHashCommonBackendLookup.factor*WordHashCommonBackendLookupPhysicalCharge.factor≤factor := by
  unfold factor
  omega

theorem put_charge {width : Nat} (base : Word width) (state : State width) :
    WordHashCommonBackendBankPutCore.charge base state≤factor*(WordHashPhysicalMutationCost.putProfile base.val state).2 := by
  let saved:=WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state
  let searched:=WordHashPhysicalKernels.query base.val saved
  let firstLogical:=(WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val saved).store).2
  let firstPhysical:=(WordHashPhysicalLoopCost.queryProfile base.val saved).2
  have firstBound : firstLogical≤WordHashCommonBackendLookupPhysicalCharge.factor*firstPhysical :=
    WordHashCommonBackendLookupPhysicalCharge.query_charge base.val saved
  have absorb (l1 l2 p1 p2 total : Nat)
      (first : l1≤WordHashCommonBackendLookupPhysicalCharge.factor*p1)
      (second : l2≤WordHashCommonBackendLookupPhysicalCharge.factor*p2) (counts : p1+p2+1≤total) :
      fixed+WordHashCommonBackendLookup.factor*l1+WordHashCommonBackendLookup.factor*l2≤factor*total := by
    calc
      fixed+WordHashCommonBackendLookup.factor*l1+WordHashCommonBackendLookup.factor*l2=
          fixed+WordHashCommonBackendLookup.factor*(l1+l2) := by rw [Nat.mul_add];omega
      _≤fixed+WordHashCommonBackendLookup.factor*
          (WordHashCommonBackendLookupPhysicalCharge.factor*p1+WordHashCommonBackendLookupPhysicalCharge.factor*p2) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add first second)) _
      _=fixed+(WordHashCommonBackendLookup.factor*WordHashCommonBackendLookupPhysicalCharge.factor)*(p1+p2) := by
        simp only [Nat.mul_add,Nat.mul_assoc]
      _≤factor+factor*(p1+p2) := Nat.add_le_add factor_bounds.1 (Nat.mul_le_mul_right _ factor_bounds.2)
      _=factor*(p1+p2+1) := by simp only [Nat.mul_add,Nat.mul_one];omega
      _≤factor*total := Nat.mul_le_mul_left factor counts
  by_cases missing : WordHashInteriorStore.test WordHashWordPut.missing
      (WordHashPhysicalKernels.query base.val (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state)).store=true
  · by_cases room : WordHashInteriorStore.test WordHashWordPut.room
        (WordHashPhysicalKernels.query base.val (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state)).store=true
    · have counts : firstPhysical+0+1≤(WordHashPhysicalMutationCost.putProfile base.val state).2 := by
        change (WordHashPhysicalLoopCost.queryProfile base.val
          (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state)).2+0+1≤_
        simp only [WordHashPhysicalMutationCost.putProfile,WordHashPhysicalMutationCost.caller_erasure,
          WordHashPhysicalLoopCost.query_erasure]
        rw [ite_eq_left missing,ite_eq_left room]
        omega
      have upper : WordHashCommonBackendBankPutCore.charge base state≤fixed+WordHashCommonBackendLookup.factor*firstLogical+
          WordHashCommonBackendLookup.factor*0 := by
        change WordHashCommonROMNativeCall.allowance+(WordHashCommonROMNativeCall.allowance+30+
          WordHashCommonBackendLookup.factor*(WordHashInteriorLookup.profile
            (WordHashPhysicalKernels.prepareQuery base.val (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state)).store).2)+
          WordHashCommonBackendPutCases.afterBound base
            (WordHashPhysicalKernels.query base.val (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state))≤fixed+WordHashCommonBackendLookup.factor*
          (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
            (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state)).store).2+WordHashCommonBackendLookup.factor*0
        unfold WordHashCommonBackendPutCases.afterBound
        rw [ite_eq_left missing,ite_eq_left room]
        have bound:=fixed_bounds.1
        omega
      exact Nat.le_trans upper (absorb firstLogical 0 firstPhysical 0 _ firstBound (by simp) counts)
    · have counts : firstPhysical+0+1≤(WordHashPhysicalMutationCost.putProfile base.val state).2 := by
        change (WordHashPhysicalLoopCost.queryProfile base.val
          (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state)).2+0+1≤_
        simp only [WordHashPhysicalMutationCost.putProfile,WordHashPhysicalMutationCost.caller_erasure,
          WordHashPhysicalLoopCost.query_erasure]
        rw [ite_eq_left missing,ite_eq_right room]
        omega
      have upper : WordHashCommonBackendBankPutCore.charge base state≤fixed+WordHashCommonBackendLookup.factor*firstLogical+
          WordHashCommonBackendLookup.factor*0 := by
        change WordHashCommonROMNativeCall.allowance+(WordHashCommonROMNativeCall.allowance+30+
          WordHashCommonBackendLookup.factor*(WordHashInteriorLookup.profile
            (WordHashPhysicalKernels.prepareQuery base.val (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state)).store).2)+
          WordHashCommonBackendPutCases.afterBound base
            (WordHashPhysicalKernels.query base.val (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state))≤fixed+WordHashCommonBackendLookup.factor*
          (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
            (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state)).store).2+WordHashCommonBackendLookup.factor*0
        unfold WordHashCommonBackendPutCases.afterBound
        rw [ite_eq_left missing,ite_eq_right room]
        have bound:=fixed_bounds.2.1
        omega
      exact Nat.le_trans upper (absorb firstLogical 0 firstPhysical 0 _ firstBound (by simp) counts)
  · let restored:=WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode searched
    let secondLogical:=(WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val restored).store).2
    let secondPhysical:=(WordHashPhysicalLoopCost.queryProfile base.val restored).2
    have secondBound : secondLogical≤WordHashCommonBackendLookupPhysicalCharge.factor*secondPhysical :=
      WordHashCommonBackendLookupPhysicalCharge.query_charge base.val restored
    have counts : firstPhysical+secondPhysical+1≤(WordHashPhysicalMutationCost.putProfile base.val state).2 := by
      change (WordHashPhysicalLoopCost.queryProfile base.val (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state)).2+
        (WordHashPhysicalLoopCost.queryProfile base.val (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode
          (WordHashPhysicalKernels.query base.val (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state)))).2+1≤_
      simp only [WordHashPhysicalMutationCost.putProfile,WordHashPhysicalMutationCost.caller_erasure,
        WordHashPhysicalLoopCost.query_erasure]
      rw [ite_eq_right missing]
      simp only [WordHashPhysicalMutationCost.overwriteProfile]
      omega
    have upper : WordHashCommonBackendBankPutCore.charge base state≤fixed+WordHashCommonBackendLookup.factor*firstLogical+
        WordHashCommonBackendLookup.factor*secondLogical := by
      change WordHashCommonROMNativeCall.allowance+(WordHashCommonROMNativeCall.allowance+30+
          WordHashCommonBackendLookup.factor*(WordHashInteriorLookup.profile
            (WordHashPhysicalKernels.prepareQuery base.val (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state)).store).2)+
          WordHashCommonBackendPutCases.afterBound base
            (WordHashPhysicalKernels.query base.val (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state))≤fixed+WordHashCommonBackendLookup.factor*
        (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
          (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state)).store).2+WordHashCommonBackendLookup.factor*
        (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
          (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode
            (WordHashPhysicalKernels.query base.val (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode state)))).store).2
      unfold WordHashCommonBackendPutCases.afterBound
      rw [ite_eq_right missing]
      have bound:=fixed_bounds.2.2.1
      omega
    exact Nat.le_trans upper (absorb firstLogical secondLogical firstPhysical secondPhysical _ firstBound secondBound counts)

theorem native_put_profile_charge (width : Nat) (base : Word width) (state : WordHashCommonBackendBankState.Live width)
    (hword : 7<2^width) (physical : State width)
    (represented : WordHashCommonBackendCore.CoreRep width state.val.backend physical) :
    (WordHashCommonBackendBankPutCore.profile width base state hword).2≤
      factor*(WordHashPhysicalMutationCost.putProfile base.val physical).2 := by
  have actual:=WordHashCommonBackendBankPutCore.run_correct_cost width base state hword physical represented
  exact Nat.le_trans actual.2 (put_charge base physical)
end DynamicLexBFS.WordHashCommonBackendPutPhysicalCharge
