module
public import WordHashCommonBackendPayload

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBankGuard
open WordHashCommonBackendBankState (Live)
open WordHashCommonBackendCore (CoreRep)
open WordHashInteriorUnlinkCost (Source)

def liftGuard (dataWidth : Nat) (state : Live dataWidth)
    (result : (WordHashCommonBackendMachine.State dataWidth × Bool) × Nat)
    (valid : WordHashCommonBackendCore.Ready dataWidth result.1.1) : (Live dataWidth × Bool) × Nat :=
  let mapped:=WordHashCommonBackendBankState.lift dataWidth state (result.1.1,result.2) valid
  ((mapped.1,result.1.2),mapped.2)

theorem lifted_refines (dataWidth : Nat) (state : Live dataWidth)
    (result : (WordHashCommonBackendMachine.State dataWidth × Bool) × Nat)
    (valid : WordHashCommonBackendCore.Ready dataWidth result.1.1)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth result.1.1 physical)
    (outcome : Bool) (he : result.1.2=outcome) (chargeBound : Nat) (hc : result.2≤chargeBound) :
    CoreRep dataWidth (liftGuard dataWidth state result valid).1.1.val.backend physical ∧
    (liftGuard dataWidth state result valid).1.2=outcome ∧ (liftGuard dataWidth state result valid).2≤chargeBound := ⟨h,he,hc⟩

def guard (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (state : Live dataWidth) : (Live dataWidth × Bool) × Nat :=
  let result:=WordHashCommonBackendPairGuard.profile dataWidth left right comparison state.val.backend
  let valid : WordHashCommonBackendCore.Ready dataWidth result.1.1 := by
    obtain ⟨cache,physical,h⟩:=WordHashCommonBackendBankState.backend_ready state
    have hp:=WordHashCommonBackendPairGuard.profile_refines dataWidth left right comparison state.val.backend physical h cache
    exact ⟨hp.2.1,physical,hp.1⟩
  liftGuard dataWidth state result valid

theorem guard_refines (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (state : Live dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (guard dataWidth left right comparison state).1.1.val.backend physical ∧
    (guard dataWidth left right comparison state).1.2=
      WordHashCommonBackendGuard.reference comparison (WordHashCommonBackendPairGuard.meaning left physical)
        (WordHashCommonBackendPairGuard.meaning right physical) ∧
    (guard dataWidth left right comparison state).2≤15 := by
  have hp:=WordHashCommonBackendPairGuard.profile_refines dataWidth left right comparison state.val.backend physical h state.property.1
  exact lifted_refines dataWidth state _ _ physical hp.1 _ hp.2.2.1 15 hp.2.2.2

def missing (dataWidth : Nat) (state : Live dataWidth) : (Live dataWidth × Bool) × Nat :=
  guard dataWidth (.register (.packet false .answerTag)) (.literal 0) .equal state

def room (dataWidth : Nat) (state : Live dataWidth) : (Live dataWidth × Bool) × Nat :=
  guard dataWidth (.register (.context .live)) (.register (.context .capacity)) .less state

theorem missing_meaning (dataWidth : Nat) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendGuard.reference .equal
      (WordHashCommonBackendPairGuard.meaning (.register (.packet false .answerTag)) physical)
      (WordHashCommonBackendPairGuard.meaning (.literal 0) physical)=
      WordHashInteriorStore.test WordHashWordPut.missing physical.store := by
  rw [WordHashInteriorStore.test_refinement]
  rfl

theorem room_meaning (dataWidth : Nat) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendGuard.reference .less
      (WordHashCommonBackendPairGuard.meaning (.register (.context .live)) physical)
      (WordHashCommonBackendPairGuard.meaning (.register (.context .capacity)) physical)=
      WordHashInteriorStore.test WordHashWordPut.room physical.store := by
  rw [WordHashInteriorStore.test_refinement]
  rfl

theorem missing_refines (dataWidth : Nat) (state : Live dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (missing dataWidth state).1.1.val.backend physical ∧
    (missing dataWidth state).1.2=WordHashInteriorStore.test WordHashWordPut.missing physical.store ∧
    (missing dataWidth state).2≤15 := by
  have hp:=guard_refines dataWidth (.register (.packet false .answerTag)) (.literal 0) .equal state physical h
  rw [missing_meaning] at hp
  exact hp

theorem room_refines (dataWidth : Nat) (state : Live dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (room dataWidth state).1.1.val.backend physical ∧
    (room dataWidth state).1.2=WordHashInteriorStore.test WordHashWordPut.room physical.store ∧
    (room dataWidth state).2≤15 := by
  have hp:=guard_refines dataWidth (.register (.context .live)) (.register (.context .capacity)) .less state physical h
  rw [room_meaning] at hp
  exact hp

end DynamicLexBFS.WordHashCommonBackendBankGuard
