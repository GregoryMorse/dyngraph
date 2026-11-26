module
public import WordHashCommonBackendBankMutation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendPutCases
open WordHashLookupPacket (Word)
open WordHashCommonBackendBankState (Live)
open WordHashCommonBackendCore (CoreRep)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendLookup.factor

def overwriteCase (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let restored:=WordHashCommonBackendBankState.call dataWidth (.caller .restore) state
  let changed:=WordHashCommonBackendBankMutation.overwrite dataWidth base restored.1 hword
  let finished:=WordHashCommonBackendBankState.call dataWidth (.kernel (.finish true)) changed.1
  (finished.1,restored.2+changed.2+finished.2)

def overwriteRun (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  let restored:=(WordHashCommonBackendBankState.call dataWidth (.caller .restore) state).1
  let changed:=WordHashCommonBackendBankMutation.overwriteRun dataWidth base restored hword
  (WordHashCommonBackendBankState.call dataWidth (.kernel (.finish true)) changed).1

theorem overwrite_erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    overwriteRun dataWidth base state hword=(overwriteCase dataWidth base state hword).1 := by
  simp only [overwriteRun,overwriteCase,WordHashCommonBackendBankMutation.overwrite_erasure]

def overwriteExpected {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) : WordHashPhysicalStack.State dataWidth :=
  WordHashPhysicalLoops.kernelRaw base.val (.finish true)
    (WordHashPhysicalKernels.overwrite base.val (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode physical))

theorem overwrite_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (overwriteCase dataWidth base state hword).1.val.backend (overwriteExpected base physical) ∧
    (overwriteCase dataWidth base state hword).2≤WordHashCommonROMNativeCall.allowance+
      ((WordHashCommonROMNativeCall.allowance+30+WordHashCommonBackendLookup.factor*
        (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
          (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode physical)).store).2)+
        56*WordHashInteriorKernelCost.overwriteInputsCode.length+WordHashCommonROMNativeCall.allowance)+
      WordHashCommonROMNativeCall.allowance := by
  have hr:=WordHashCommonBackendBankState.caller_refines dataWidth .restore state physical h
  have ho:=WordHashCommonBackendBankMutation.overwrite_refines dataWidth base _ hword _ hr.1
  have hf:=WordHashCommonBackendBankFixed.kernel_refines dataWidth base (.finish true) _ _ ho.1
  exact ⟨hf.1,Nat.add_le_add (Nat.add_le_add hr.2 ho.2) hf.2⟩

def afterExpected {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) : WordHashPhysicalStack.State dataWidth :=
  if WordHashInteriorStore.test WordHashWordPut.missing physical.store then
    if WordHashInteriorStore.test WordHashWordPut.room physical.store then
      WordHashPhysicalLoops.kernelRaw base.val .flag (WordHashPhysicalLoops.kernelRaw base.val .insert
        (WordHashPhysicalStack.run base.val WordHashInteriorKernelCost.putInputsCode
          (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode physical)))
    else WordHashPhysicalLoops.kernelRaw base.val (.finish false) physical
  else overwriteExpected base physical

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let checked:=WordHashCommonBackendBankGuard.missing dataWidth state
  if checked.1.2 then
    let sized:=WordHashCommonBackendBankGuard.room dataWidth checked.1.1
    if sized.1.2 then
      let result:=WordHashCommonBackendBankMutation.insert dataWidth base sized.1.1
      (result.1,checked.2+sized.2+result.2)
    else
      let result:=WordHashCommonBackendBankState.call dataWidth (.kernel (.finish false)) sized.1.1
      (result.1,checked.2+sized.2+result.2)
  else
    let result:=overwriteCase dataWidth base checked.1.1 hword
    (result.1,checked.2+result.2)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  let checked:=WordHashCommonBackendBankGuard.missing dataWidth state
  if checked.1.2 then
    let sized:=WordHashCommonBackendBankGuard.room dataWidth checked.1.1
    if sized.1.2 then (WordHashCommonBackendBankMutation.insert dataWidth base sized.1.1).1
    else (WordHashCommonBackendBankState.call dataWidth (.kernel (.finish false)) sized.1.1).1
  else overwriteRun dataWidth base checked.1.1 hword

theorem run_erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    run dataWidth base state hword=(profile dataWidth base state hword).1 := by
  simp only [run,profile]
  split
  · split <;> rfl
  · exact overwrite_erasure dataWidth base _ hword

theorem profile_correct (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (profile dataWidth base state hword).1.val.backend (afterExpected base physical) := by
  have hm:=WordHashCommonBackendBankGuard.missing_refines dataWidth state physical h
  by_cases missing : WordHashInteriorStore.test WordHashWordPut.missing physical.store=true
  · have hr:=WordHashCommonBackendBankGuard.room_refines dataWidth (WordHashCommonBackendBankGuard.missing dataWidth state).1.1 physical hm.1
    by_cases room : WordHashInteriorStore.test WordHashWordPut.room physical.store=true
    · have hi:=WordHashCommonBackendBankMutation.insert_refines dataWidth base
        (WordHashCommonBackendBankGuard.room dataWidth (WordHashCommonBackendBankGuard.missing dataWidth state).1.1).1.1 physical hr.1
      simpa only [profile,afterExpected,hm.2.1,hr.2.1,missing,room,ite_true] using hi.1
    · have hf:=WordHashCommonBackendBankFixed.kernel_refines dataWidth base (.finish false)
        (WordHashCommonBackendBankGuard.room dataWidth (WordHashCommonBackendBankGuard.missing dataWidth state).1.1).1.1 physical hr.1
      simpa only [profile,afterExpected,hm.2.1,hr.2.1,missing,room,Bool.false_eq_true,ite_true,ite_false] using hf.1
  · have ho:=overwrite_refines dataWidth base (WordHashCommonBackendBankGuard.missing dataWidth state).1.1 hword physical hm.1
    simpa only [profile,afterExpected,hm.2.1,missing,Bool.false_eq_true,ite_false] using ho.1

def afterBound {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) : Nat :=
  if WordHashInteriorStore.test WordHashWordPut.missing physical.store then
    if WordHashInteriorStore.test WordHashWordPut.room physical.store then
      15+15+(WordHashCommonROMNativeCall.allowance+56*WordHashInteriorKernelCost.putInputsCode.length+
        WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)
    else 15+15+WordHashCommonROMNativeCall.allowance
  else 15+(WordHashCommonROMNativeCall.allowance+
      ((WordHashCommonROMNativeCall.allowance+30+WordHashCommonBackendLookup.factor*
        (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
          (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode physical)).store).2)+
        56*WordHashInteriorKernelCost.overwriteInputsCode.length+WordHashCommonROMNativeCall.allowance)+
      WordHashCommonROMNativeCall.allowance)

theorem profile_charge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    (profile dataWidth base state hword).2≤afterBound base physical := by
  have hm:=WordHashCommonBackendBankGuard.missing_refines dataWidth state physical h
  by_cases missing : WordHashInteriorStore.test WordHashWordPut.missing physical.store=true
  · have hr:=WordHashCommonBackendBankGuard.room_refines dataWidth (WordHashCommonBackendBankGuard.missing dataWidth state).1.1 physical hm.1
    by_cases room : WordHashInteriorStore.test WordHashWordPut.room physical.store=true
    · have hi:=WordHashCommonBackendBankMutation.insert_refines dataWidth base
        (WordHashCommonBackendBankGuard.room dataWidth (WordHashCommonBackendBankGuard.missing dataWidth state).1.1).1.1 physical hr.1
      simpa only [profile,afterBound,hm.2.1,hr.2.1,missing,room,ite_true] using
        Nat.add_le_add (Nat.add_le_add hm.2.2 hr.2.2) hi.2
    · have hf:=WordHashCommonBackendBankFixed.kernel_refines dataWidth base (.finish false)
        (WordHashCommonBackendBankGuard.room dataWidth (WordHashCommonBackendBankGuard.missing dataWidth state).1.1).1.1 physical hr.1
      simpa only [profile,afterBound,hm.2.1,hr.2.1,missing,room,Bool.false_eq_true,ite_true,ite_false] using
        Nat.add_le_add (Nat.add_le_add hm.2.2 hr.2.2) hf.2
  · have ho:=overwrite_refines dataWidth base (WordHashCommonBackendBankGuard.missing dataWidth state).1.1 hword physical hm.1
    simpa only [profile,afterBound,hm.2.1,missing,Bool.false_eq_true,ite_false] using Nat.add_le_add hm.2.2 ho.2

end DynamicLexBFS.WordHashCommonBackendPutCases
