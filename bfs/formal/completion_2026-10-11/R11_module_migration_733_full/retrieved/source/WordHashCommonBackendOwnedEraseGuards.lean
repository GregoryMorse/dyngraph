module
public import WordHashCommonBackendOwnedEraseFront

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedEraseGuards
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready withBackend)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashInteriorUnlinkCost (Source)

def guard (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (state : State dataWidth) : (State dataWidth×Bool)×Nat :=
  let result:=WordHashCommonBackendPairGuard.profile dataWidth left right comparison state.current.control.bank.bank.backend
  ((withBackend dataWidth state result.1.1,result.1.2),result.2)

theorem guard_correct_cost (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (state : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (guard dataWidth left right comparison state).1.1.current.control physical ∧
    Cache dataWidth (guard dataWidth left right comparison state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (guard dataWidth left right comparison state).1.1 input ∧
    (guard dataWidth left right comparison state).1.2=WordHashCommonBackendGuard.reference comparison
      (WordHashCommonBackendPairGuard.meaning left physical.core) (WordHashCommonBackendPairGuard.meaning right physical.core) ∧
    (guard dataWidth left right comparison state).2≤15 := by
  have hp:=WordHashCommonBackendPairGuard.profile_refines dataWidth left right comparison
    state.current.control.bank.bank.backend physical.core h.1 cache
  exact ⟨⟨hp.1,h.2⟩,hp.2.1,owned,hp.2.2.1,hp.2.2.2⟩

theorem guard_ready (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (guard dataWidth left right comparison state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=guard_correct_cost dataWidth left right comparison state input physical h cache owned
  exact ⟨hp.2.1,input,physical,hp.1,hp.2.2.1⟩

def missing (dataWidth : Nat) (state : State dataWidth) : (State dataWidth×Bool)×Nat :=
  guard dataWidth (.register (.packet false .answerTag)) (.literal 0) .equal state

theorem missing_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (missing dataWidth state).1.1.current.control physical ∧
    Cache dataWidth (missing dataWidth state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (missing dataWidth state).1.1 input ∧
    (missing dataWidth state).1.2=WordHashInteriorStore.test WordHashWordErase.missing physical.core.store ∧
    (missing dataWidth state).2≤15 := by
  have hp:=guard_correct_cost dataWidth (.register (.packet false .answerTag)) (.literal 0) .equal state input physical h cache owned
  have he : WordHashCommonBackendGuard.reference .equal
      (WordHashCommonBackendPairGuard.meaning (.register (.packet false .answerTag)) physical.core)
      (WordHashCommonBackendPairGuard.meaning (.literal 0) physical.core)=
      WordHashInteriorStore.test WordHashWordErase.missing physical.core.store := by
    rw [WordHashInteriorStore.test_refinement]
    rfl
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1.trans he,hp.2.2.2.2⟩

theorem missing_ready (dataWidth : Nat) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (missing dataWidth state).1.1 :=
  guard_ready dataWidth (.register (.packet false .answerTag)) (.literal 0) .equal state ready

def loadMissing (dataWidth : Nat) (state : State dataWidth) : (State dataWidth×Bool)×Nat :=
  guard dataWidth (.register (.packet false .nodeTag)) (.literal 0) .equal state

theorem load_missing_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (loadMissing dataWidth state).1.1.current.control physical ∧
    Cache dataWidth (loadMissing dataWidth state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (loadMissing dataWidth state).1.1 input ∧
    (loadMissing dataWidth state).1.2=WordHashInteriorStore.test WordHashWordErase.loadMissing physical.core.store ∧
    (loadMissing dataWidth state).2≤15 := by
  have hp:=guard_correct_cost dataWidth (.register (.packet false .nodeTag)) (.literal 0) .equal state input physical h cache owned
  have he : WordHashCommonBackendGuard.reference .equal
      (WordHashCommonBackendPairGuard.meaning (.register (.packet false .nodeTag)) physical.core)
      (WordHashCommonBackendPairGuard.meaning (.literal 0) physical.core)=
      WordHashInteriorStore.test WordHashWordErase.loadMissing physical.core.store := by
    rw [WordHashInteriorStore.test_refinement]
    rfl
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1.trans he,hp.2.2.2.2⟩

theorem load_missing_ready (dataWidth : Nat) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (loadMissing dataWidth state).1.1 :=
  guard_ready dataWidth (.register (.packet false .nodeTag)) (.literal 0) .equal state ready

def isLast (dataWidth : Nat) (state : State dataWidth) : (State dataWidth×Bool)×Nat :=
  let result:=WordHashCommonBackendEraseStages.lastProfile dataWidth state.current.control.bank.bank.backend
  ((withBackend dataWidth state result.1.1,result.1.2),result.2)

theorem last_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (isLast dataWidth state).1.1.current.control physical ∧
    Cache dataWidth (isLast dataWidth state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (isLast dataWidth state).1.1 input ∧
    (isLast dataWidth state).1.2=WordHashPhysicalErase.isLast physical.core ∧
    (isLast dataWidth state).2≤22 := by
  have hp:=WordHashCommonBackendEraseStages.last_profile_refines dataWidth
    state.current.control.bank.bank.backend physical.core h.1 cache
  exact ⟨⟨hp.1,h.2⟩,hp.2.1,owned,hp.2.2.1,hp.2.2.2⟩

theorem last_ready (dataWidth : Nat) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (isLast dataWidth state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=last_correct_cost dataWidth state input physical h cache owned
  exact ⟨hp.2.1,input,physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedEraseGuards
