module
public import WordHashCommonBackendPreparation
public import WordHashCommonBackendLookupRuntime

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendQuery
open WordHashLookupPacket (Word)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendLookupControl (Live)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendLookup.factor

def runPrepared (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat) : Live dataWidth :=
  WordHashCommonBackendLookupRuntime.run dataWidth base prepared.1

def profilePrepared (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat) : Live dataWidth × Nat :=
  let searched:=WordHashCommonBackendLookup.profile dataWidth base prepared.1
  (searched.1,prepared.2+searched.2)

theorem prepared_erasure (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat) :
    runPrepared dataWidth base prepared=(profilePrepared dataWidth base prepared).1 :=
  WordHashCommonBackendLookupRuntime.run_eq_profile dataWidth base _

theorem prepared_correct_cost (dataWidth : Nat) (base : Word dataWidth) (prepared : Live dataWidth × Nat)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth prepared.1.val physical)
    (budget : Nat) (hc : prepared.2≤budget) :
    CoreRep dataWidth (runPrepared dataWidth base prepared).val (WordHashPhysicalLoops.lookup base.val physical) ∧
    (profilePrepared dataWidth base prepared).2≤budget+
      WordHashCommonBackendLookup.factor*(WordHashInteriorLookup.profile physical.store).2 := by
  have hs:=WordHashCommonBackendLookupRuntime.run_reference_charge dataWidth base prepared.1 physical h
  exact ⟨hs.1,Nat.add_le_add hc hs.2⟩

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  runPrepared dataWidth base (WordHashCommonBackendPreparation.prepare dataWidth base true state hword)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  profilePrepared dataWidth base (WordHashCommonBackendPreparation.prepare dataWidth base true state hword)

theorem run_eq_profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    run dataWidth base state hword=(profile dataWidth base state hword).1 :=
  prepared_erasure dataWidth base _

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val physical) :
    CoreRep dataWidth (run dataWidth base state hword).val (WordHashPhysicalKernels.query base.val physical) ∧
    (profile dataWidth base state hword).2≤WordHashCommonROMNativeCall.allowance+30+
      WordHashCommonBackendLookup.factor*(WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val physical).store).2 := by
  have hp:=WordHashCommonBackendPreparation.prepare_refines dataWidth base true state hword physical h
  have hc:=hp.2
  simp only [ite_true] at hc
  exact prepared_correct_cost dataWidth base
    (WordHashCommonBackendPreparation.prepare dataWidth base true state hword)
    (WordHashPhysicalKernels.prepareQuery base.val physical) hp.1
    (WordHashCommonROMNativeCall.allowance+30) hc

end DynamicLexBFS.WordHashCommonBackendQuery
