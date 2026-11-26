module
public import WordHashCommonBackendBankFront
public import WordHashCommonBackendQuery

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBankState
open WordHashLookupPacket (Word)
open WordHashCommonBackendIngress (State InputRep)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendLookup.factor

def Ready (dataWidth : Nat) (state : State dataWidth) : Prop :=
  Cache dataWidth state.backend ∧ ∃ physical input,CoreRep dataWidth state.backend physical ∧ InputRep state input

abbrev Live (dataWidth : Nat) := {state : State dataWidth // Ready dataWidth state}

theorem backend_ready {dataWidth : Nat} (state : Live dataWidth) :
    WordHashCommonBackendCore.Ready dataWidth state.val.backend := by
  obtain ⟨cache,physical,input,h,hi⟩:=state.property
  exact ⟨cache,physical,h⟩

def lift (dataWidth : Nat) (state : Live dataWidth)
    (next : WordHashCommonBackendMachine.State dataWidth × Nat)
    (valid : WordHashCommonBackendCore.Ready dataWidth next.1) : Live dataWidth × Nat :=
  let ready : Ready dataWidth {state.val with backend:=next.1} := by
    obtain ⟨cache,physical,h⟩:=valid
    obtain ⟨_,_,input,_,hi⟩:=state.property
    exact ⟨cache,physical,input,h,hi⟩
  (⟨{state.val with backend:=next.1},ready⟩,next.2)

theorem lift_backend (dataWidth : Nat) (state : Live dataWidth)
    (next : WordHashCommonBackendMachine.State dataWidth × Nat)
    (valid : WordHashCommonBackendCore.Ready dataWidth next.1) :
    (lift dataWidth state next valid).1.val.backend=next.1 := rfl

theorem lift_count (dataWidth : Nat) (state : Live dataWidth)
    (next : WordHashCommonBackendMachine.State dataWidth × Nat)
    (valid : WordHashCommonBackendCore.Ready dataWidth next.1) :
    (lift dataWidth state next valid).2=next.2 := rfl

theorem lift_input (dataWidth : Nat) (state : Live dataWidth)
    (next : WordHashCommonBackendMachine.State dataWidth × Nat)
    (valid : WordHashCommonBackendCore.Ready dataWidth next.1)
    (input : WordHashCallerIngress.Input dataWidth) (hi : InputRep state.val input) :
    InputRep (lift dataWidth state next valid).1.val input := hi

theorem lift_refines (dataWidth : Nat) (state : Live dataWidth)
    (next : WordHashCommonBackendMachine.State dataWidth × Nat)
    (valid : WordHashCommonBackendCore.Ready dataWidth next.1)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth next.1 physical) :
    CoreRep dataWidth (lift dataWidth state next valid).1.val.backend physical := h

theorem lift_correct_count (dataWidth : Nat) (state : Live dataWidth)
    (next : WordHashCommonBackendMachine.State dataWidth × Nat)
    (valid : WordHashCommonBackendCore.Ready dataWidth next.1)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth next.1 physical)
    (budget : Nat) (hc : next.2≤budget) :
    CoreRep dataWidth (lift dataWidth state next valid).1.val.backend physical ∧
    (lift dataWidth state next valid).2≤budget := ⟨h,hc⟩

theorem callback_ready (dataWidth : Nat) (entry : WordHashCommonFamily.Entry)
    (state : Live dataWidth) : WordHashCommonBackendCore.Ready dataWidth
      (WordHashCommonBackendMachine.execute (.callback entry) state.val.backend).1 := by
  obtain ⟨cache,physical,h⟩:=backend_ready state
  have hp:=WordHashCommonBackendCore.callback_refines dataWidth entry state.val.backend physical h cache
  exact ⟨hp.2.1,_,hp.1⟩

def call (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (state : Live dataWidth) : Live dataWidth × Nat :=
  lift dataWidth state (WordHashCommonBackendMachine.execute (.callback entry) state.val.backend)
    (callback_ready dataWidth entry state)

theorem call_refines (dataWidth : Nat) (entry : WordHashCommonFamily.Entry) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (call dataWidth entry state).1.val.backend
      {physical with store:=(WordHashCommonSource.reference (WordHashCommonFamily.source entry) physical.store).1} ∧
    (call dataWidth entry state).2≤WordHashCommonROMNativeCall.allowance := by
  have hp:=WordHashCommonBackendCore.callback_refines dataWidth entry state.val.backend physical h state.property.1
  exact lift_correct_count dataWidth state _ _ _ hp.1 _ hp.2.2

theorem caller_refines (dataWidth : Nat) (entry : WordHashCommonFamily.Caller) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (call dataWidth (.caller entry) state).1.val.backend
      (WordHashPhysicalCaller.raw (WordHashCommonFamily.callerCode entry) physical) ∧
    (call dataWidth (.caller entry) state).2≤WordHashCommonROMNativeCall.allowance := by
  have hp:=call_refines dataWidth (.caller entry) state physical h
  rw [WordHashCommonBackendCaller.caller_store] at hp
  exact hp

def backendLive {dataWidth : Nat} (state : Live dataWidth) : WordHashCommonBackendLookupControl.Live dataWidth :=
  ⟨state.val.backend,backend_ready state⟩

def queryResult (dataWidth : Nat) (state : Live dataWidth)
    (result : WordHashCommonBackendLookupControl.Live dataWidth × Nat) : Live dataWidth × Nat :=
  lift dataWidth state (result.1.val,result.2) result.1.property

theorem query_result_refines (dataWidth : Nat) (state : Live dataWidth)
    (result : WordHashCommonBackendLookupControl.Live dataWidth × Nat)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth result.1.val physical)
    (budget : Nat) (hc : result.2≤budget) :
    CoreRep dataWidth (queryResult dataWidth state result).1.val.backend physical ∧
    (queryResult dataWidth state result).2≤budget := ⟨h,hc⟩

def lookup (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  queryResult dataWidth state (WordHashCommonBackendQuery.profile dataWidth base (backendLive state) hword)

theorem query_result_state (dataWidth : Nat) (state : Live dataWidth)
    (left right : WordHashCommonBackendLookupControl.Live dataWidth × Nat) (same : left.1=right.1) :
    (queryResult dataWidth state left).1=(queryResult dataWidth state right).1 := by
  apply Subtype.ext
  change {state.val with backend:=left.1.val}={state.val with backend:=right.1.val}
  rw [same]

def lookupRun (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  (queryResult dataWidth state (WordHashCommonBackendQuery.run dataWidth base (backendLive state) hword,0)).1

theorem lookup_erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    lookupRun dataWidth base state hword=(lookup dataWidth base state hword).1 :=
  query_result_state dataWidth state _ _ (WordHashCommonBackendQuery.run_eq_profile dataWidth base (backendLive state) hword)

theorem lookup_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (lookup dataWidth base state hword).1.val.backend (WordHashPhysicalKernels.query base.val physical) ∧
    (lookup dataWidth base state hword).2≤WordHashCommonROMNativeCall.allowance+30+
      WordHashCommonBackendLookup.factor*(WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val physical).store).2 := by
  have hp:=WordHashCommonBackendQuery.run_correct_cost dataWidth base (backendLive state) hword physical h
  rw [WordHashCommonBackendQuery.run_eq_profile] at hp
  exact query_result_refines dataWidth state _ _ hp.1 _ hp.2

end DynamicLexBFS.WordHashCommonBackendBankState
