module
public import WordHashCommonBackendPutCases

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBankPutCore
open WordHashLookupPacket (Word)
open WordHashCommonBackendBankState (Live)
open WordHashCommonBackendCore (CoreRep)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendLookup.factor

def profilePrepared (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let changed:=WordHashCommonBackendPutCases.profile dataWidth base prepared.1 hword
  (changed.1,prepared.2+changed.2)

def runPrepared (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendPutCases.run dataWidth base prepared.1 hword

theorem prepared_erasure (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat) (hword : 7<2^dataWidth) :
    runPrepared dataWidth base prepared hword=(profilePrepared dataWidth base prepared hword).1 :=
  WordHashCommonBackendPutCases.run_erasure dataWidth base prepared.1 hword

theorem prepared_correct_cost (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth prepared.1.val.backend physical)
    (chargeBound : Nat) (hc : prepared.2≤chargeBound) :
    CoreRep dataWidth (runPrepared dataWidth base prepared hword).val.backend
      (WordHashCommonBackendPutCases.afterExpected base physical) ∧
    (profilePrepared dataWidth base prepared hword).2≤chargeBound+WordHashCommonBackendPutCases.afterBound base physical := by
  have hp:=WordHashCommonBackendPutCases.profile_correct dataWidth base prepared.1 hword physical h
  have hb:=WordHashCommonBackendPutCases.profile_charge dataWidth base prepared.1 hword physical h
  rw [prepared_erasure]
  exact ⟨hp,Nat.add_le_add hc hb⟩

def startFromSaved (dataWidth : Nat) (base : Word dataWidth) (saved : Live dataWidth × Nat) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let queried:=WordHashCommonBackendBankState.lookup dataWidth base saved.1 hword
  (queried.1,saved.2+queried.2)

def start (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  startFromSaved dataWidth base (WordHashCommonBackendBankState.call dataWidth (.caller .save) state) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  profilePrepared dataWidth base (start dataWidth base state hword) hword

def runFromSaved (dataWidth : Nat) (base : Word dataWidth) (saved : Live dataWidth × Nat) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendPutCases.run dataWidth base (WordHashCommonBackendBankState.lookupRun dataWidth base saved.1 hword) hword

theorem saved_erasure (dataWidth : Nat) (base : Word dataWidth) (saved : Live dataWidth × Nat) (hword : 7<2^dataWidth) :
    runFromSaved dataWidth base saved hword=(profilePrepared dataWidth base (startFromSaved dataWidth base saved hword) hword).1 := by
  have hs:=congrArg (fun next : Live dataWidth=>WordHashCommonBackendPutCases.run dataWidth base next hword)
    (WordHashCommonBackendBankState.lookup_erasure dataWidth base saved.1 hword)
  exact hs.trans (prepared_erasure dataWidth base (startFromSaved dataWidth base saved hword) hword)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  runFromSaved dataWidth base (WordHashCommonBackendBankState.call dataWidth (.caller .save) state) hword

theorem run_erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    run dataWidth base state hword=(profile dataWidth base state hword).1 :=
  saved_erasure dataWidth base _ hword

def searched {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) : WordHashPhysicalStack.State dataWidth :=
  WordHashPhysicalKernels.query base.val (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode physical)

theorem physical_composition {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendPutCases.afterExpected base (searched base physical)=WordHashPhysicalKernels.put base.val physical := by
  rfl

theorem start_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (start dataWidth base state hword).1.val.backend (searched base physical) ∧
    (start dataWidth base state hword).2≤WordHashCommonROMNativeCall.allowance+
      (WordHashCommonROMNativeCall.allowance+30+WordHashCommonBackendLookup.factor*
        (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
          (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode physical)).store).2) := by
  have hs:=WordHashCommonBackendBankState.caller_refines dataWidth .save state physical h
  have hq:=WordHashCommonBackendBankState.lookup_refines dataWidth base _ hword _ hs.1
  exact ⟨hq.1,Nat.add_le_add hs.2 hq.2⟩

def charge {dataWidth : Nat} (base : Word dataWidth) (physical : WordHashPhysicalStack.State dataWidth) : Nat :=
  WordHashCommonROMNativeCall.allowance+
    (WordHashCommonROMNativeCall.allowance+30+WordHashCommonBackendLookup.factor*
      (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
        (WordHashPhysicalCaller.raw WordHashCallerIR.saveCode physical)).store).2)+
    WordHashCommonBackendPutCases.afterBound base (searched base physical)

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (run dataWidth base state hword).val.backend (WordHashPhysicalKernels.put base.val physical) ∧
    (profile dataWidth base state hword).2≤charge base physical := by
  have hs:=start_correct_cost dataWidth base state hword physical h
  have hp:=prepared_correct_cost dataWidth base (start dataWidth base state hword) hword (searched base physical) hs.1 _ hs.2
  rw [prepared_erasure,physical_composition] at hp
  rw [run_erasure]
  exact hp

end DynamicLexBFS.WordHashCommonBackendBankPutCore
