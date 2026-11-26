module
public import WordHashCommonBackendBankDepth

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBankUnlinkLoop
open WordHashLookupPacket (Word word)
open WordHashCommonBackendBankDepth (Live liftDepth)
open WordHashCommonBackendCore (CoreRep)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendUnlink.factor

theorem result_state (dataWidth : Nat) (state : Live dataWidth)
    (left right : WordHashCommonBackendUnlinkControl.Live dataWidth × Nat) (same : left.1=right.1) :
    (liftDepth dataWidth state left).1=(liftDepth dataWidth state right).1 := by
  apply Subtype.ext
  change WordHashCommonBackendBankDepth.CoreState.mk
      {state.val.bank with backend:=left.1.val.backend} left.1.val.depth=
    WordHashCommonBackendBankDepth.CoreState.mk
      {state.val.bank with backend:=right.1.val.backend} right.1.val.depth
  rw [same]

def runPrepared (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (prepared : WordHashCommonBackendUnlinkControl.Live dataWidth × Nat) (hword : 7<2^dataWidth) : Live dataWidth :=
  (liftDepth dataWidth state (WordHashCommonBackendUnlinkChain.run dataWidth base prepared.1 hword,0)).1

def chargeResult (dataWidth : Nat) (prefixCharge : Nat)
    (result : WordHashCommonBackendUnlinkControl.Live dataWidth × Nat) : WordHashCommonBackendUnlinkControl.Live dataWidth × Nat :=
  (result.1,prefixCharge+result.2)

theorem charged_result_correct (dataWidth : Nat) (state : Live dataWidth) (prefixCharge : Nat)
    (result : WordHashCommonBackendUnlinkControl.Live dataWidth × Nat)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (h : WordHashCommonBackendDepth.Rep dataWidth result.1.val physical depth)
    (prefixBound tailBound : Nat) (hp : prefixCharge≤prefixBound) (ht : result.2≤tailBound) :
    CoreRep dataWidth (liftDepth dataWidth state (chargeResult dataWidth prefixCharge result)).1.val.bank.backend physical ∧
    (liftDepth dataWidth state (chargeResult dataWidth prefixCharge result)).1.val.depth=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) depth ∧
    (liftDepth dataWidth state (chargeResult dataWidth prefixCharge result)).2≤prefixBound+tailBound :=
  WordHashCommonBackendBankDepth.lift_depth_refines dataWidth state (chargeResult dataWidth prefixCharge result)
    physical depth h (prefixBound+tailBound) (Nat.add_le_add hp ht)

def profilePrepared (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (prepared : WordHashCommonBackendUnlinkControl.Live dataWidth × Nat) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let result:=WordHashCommonBackendUnlinkChain.profile dataWidth base prepared.1 hword
  liftDepth dataWidth state (chargeResult dataWidth prepared.2 result)

theorem prepared_erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (prepared : WordHashCommonBackendUnlinkControl.Live dataWidth × Nat) (hword : 7<2^dataWidth) :
    runPrepared dataWidth base state prepared hword=(profilePrepared dataWidth base state prepared hword).1 :=
  result_state dataWidth state _ _ (WordHashCommonBackendUnlinkChain.run_eq_profile dataWidth base prepared.1 hword)

theorem prepared_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (prepared : WordHashCommonBackendUnlinkControl.Live dataWidth × Nat) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (h : WordHashCommonBackendDepth.Rep dataWidth prepared.1.val physical depth)
    (budget : Nat) (hc : prepared.2≤budget) :
    CoreRep dataWidth (runPrepared dataWidth base state prepared hword).val.bank.backend
      (WordHashPhysicalKernels.unlinkChain base.val physical) ∧
    (runPrepared dataWidth base state prepared hword).val.depth=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (profilePrepared dataWidth base state prepared hword).2≤budget+
      ((WordHashCommonROMNativeCall.allowance+240)+
       (WordHashCommonBackendUnlink.factor*WordHashUnlinkMachine.visits base.val
         (WordHashCommonBackendUnlinkEdges.prefixExpected base physical)+2)+
       (WordHashCommonROMNativeCall.allowance+392)) := by
  have hp:=WordHashCommonBackendUnlinkChain.run_correct_cost dataWidth base prepared.1 hword physical depth h
  rw [WordHashCommonBackendUnlinkChain.run_eq_profile] at hp
  rw [prepared_erasure]
  exact charged_result_correct dataWidth state prepared.2
    (WordHashCommonBackendUnlinkChain.profile dataWidth base prepared.1 hword)
    (WordHashPhysicalKernels.unlinkChain base.val physical) (word dataWidth 0) hp.1 budget _ hc hp.2

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  runPrepared dataWidth base state (WordHashCommonBackendBankDepth.clearDepth dataWidth state) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  profilePrepared dataWidth base state (WordHashCommonBackendBankDepth.clearDepth dataWidth state) hword

theorem run_erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    run dataWidth base state hword=(profile dataWidth base state hword).1 := prepared_erasure dataWidth base state _ hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.bank.backend physical) :
    CoreRep dataWidth (run dataWidth base state hword).val.bank.backend (WordHashPhysicalKernels.unlinkChain base.val physical) ∧
    (run dataWidth base state hword).val.depth=
      WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget) (word dataWidth 0) ∧
    (profile dataWidth base state hword).2≤2+
      ((WordHashCommonROMNativeCall.allowance+240)+
       (WordHashCommonBackendUnlink.factor*WordHashUnlinkMachine.visits base.val
         (WordHashCommonBackendUnlinkEdges.prefixExpected base physical)+2)+
       (WordHashCommonROMNativeCall.allowance+392)) := by
  have hi:=WordHashCommonBackendBankDepth.initialize_refines dataWidth state physical h
  have hc:=WordHashCommonBackendBankDepth.initialize_count dataWidth state
  exact prepared_correct_cost dataWidth base state (WordHashCommonBackendBankDepth.clearDepth dataWidth state) hword
    physical (word dataWidth 0) hi 2 (Nat.le_of_eq hc)

end DynamicLexBFS.WordHashCommonBackendBankUnlinkLoop
