module
public import WordHashCommonBackendCounterWrite
public import WordHashCommonBackendCounterResult
public import WordHashCommonBackendStagingErasure

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendControlRefreshStage
open WordHashLookupPacket (Word)
open WordHashCommonBackendControlState (State Rep value)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)

def zero (dataWidth : Nat) (target : WordHashCallerIR.Location) (state : State dataWidth) : State dataWidth×Nat :=
  let result:=WordHashCommonBackendMachine.execute
    (WordHashCommonBackendArgumentStage.assignment dataWidth (.literal 0) target) state.bank.bank.backend
  ({state with bank:={state.bank with bank:={state.bank.bank with backend:=result.1}}},result.2)

def zeroReference {dataWidth : Nat} (target : WordHashCallerIR.Location)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  {physical with core:=WordHashCommonBackendArgumentStage.assignmentReference (.literal 0) target physical.core}

theorem zero_refines (dataWidth : Nat) (target : WordHashCallerIR.Location) (state : State dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    Rep (zero dataWidth target state).1 (zeroReference target physical) ∧
    Cache dataWidth (zero dataWidth target state).1.bank.bank.backend ∧ (zero dataWidth target state).2≤10 := by
  have hp:=WordHashCommonBackendArgumentStage.assignment_refines dataWidth (.literal 0) target
    state.bank.bank.backend physical.core h.1 cache
  refine ⟨⟨hp.1,?_⟩,hp.2.1,hp.2.2⟩
  intro counter
  cases counter <;> exact h.2 _

theorem zero_preserves (dataWidth : Nat) (target : WordHashCallerIR.Location) (state : State dataWidth) :
    (zero dataWidth target state).1.bank.depth=state.bank.depth ∧
    (zero dataWidth target state).1.bank.bank.incoming=state.bank.bank.incoming ∧
    (zero dataWidth target state).1.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  exact ⟨rfl,rfl,WordHashCommonBackendArgumentStage.assignment_address dataWidth (.literal 0) target state.bank.bank.backend⟩

def reference {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashPhysicalControl.State dataWidth :=
  zeroReference (.argument .live) (zeroReference (.argument .initialized)
    (WordHashCommonBackendCounterWrite.reference (liveCounter destination) (.argument .capacity)
      (WordHashCommonBackendCounterWrite.reference (headCounter destination) (.argument .start) physical)))

def profile (dataWidth : Nat) (destination : Bool) (state : State dataWidth) : State dataWidth×Nat :=
  let heads:=WordHashCommonBackendCounterWrite.profile dataWidth (headCounter destination) (.argument .start) state
  let lives:=WordHashCommonBackendCounterWrite.profile dataWidth (liveCounter destination) (.argument .capacity) heads.1
  let next:=zero dataWidth (.argument .initialized) lives.1
  let limit:=zero dataWidth (.argument .live) next.1
  (limit.1,heads.2+lives.2+next.2+limit.2)

theorem profile_refines (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    Rep (profile dataWidth destination state).1 (reference destination physical) ∧
    Cache dataWidth (profile dataWidth destination state).1.bank.bank.backend ∧
    (profile dataWidth destination state).2≤32 := by
  let heads:=WordHashCommonBackendCounterWrite.profile dataWidth (headCounter destination) (.argument .start) state
  let lives:=WordHashCommonBackendCounterWrite.profile dataWidth (liveCounter destination) (.argument .capacity) heads.1
  let next:=zero dataWidth (.argument .initialized) lives.1
  have hh:=WordHashCommonBackendCounterWrite.profile_refines dataWidth (headCounter destination) (.argument .start) state physical h cache
  have hl:=WordHashCommonBackendCounterWrite.profile_refines dataWidth (liveCounter destination) (.argument .capacity) heads.1
    (WordHashCommonBackendCounterWrite.reference (headCounter destination) (.argument .start) physical) hh.1 hh.2.1
  have hn:=zero_refines dataWidth (.argument .initialized) lives.1 _ hl.1 hl.2.1
  have hz:=zero_refines dataWidth (.argument .live) next.1 _ hn.1 hn.2.1
  refine ⟨hz.1,hz.2.1,?_⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hh.2.2 hl.2.2) hn.2.2) hz.2.2

theorem profile_preserves (dataWidth : Nat) (destination : Bool) (state : State dataWidth) :
    (profile dataWidth destination state).1.bank.depth=state.bank.depth ∧
    (profile dataWidth destination state).1.bank.bank.incoming=state.bank.bank.incoming ∧
    (profile dataWidth destination state).1.counters=state.counters ∧
    (profile dataWidth destination state).1.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  let heads:=WordHashCommonBackendCounterWrite.profile dataWidth (headCounter destination) (.argument .start) state
  let lives:=WordHashCommonBackendCounterWrite.profile dataWidth (liveCounter destination) (.argument .capacity) heads.1
  let next:=zero dataWidth (.argument .initialized) lives.1
  have hh:=WordHashCommonBackendCounterWrite.profile_preserves dataWidth (headCounter destination) (.argument .start) state
  have hl:=WordHashCommonBackendCounterWrite.profile_preserves dataWidth (liveCounter destination) (.argument .capacity) heads.1
  have hn:=zero_preserves dataWidth (.argument .initialized) lives.1
  have hz:=zero_preserves dataWidth (.argument .live) next.1
  exact ⟨rfl,rfl,rfl,hz.2.2.trans (hn.2.2.trans (hl.2.2.trans hh.2.2))⟩

def input {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCallerIngress.Input dataWidth :=
  WordHashInteriorPorts.source (WordHashCommonBackendControlInit.frame physical.core)
    ⟨physical.core.store.heap,value physical (headCounter destination),value physical (liveCounter destination)⟩
    (WordHashCommonBackendArgumentStage.scratch physical.core)

theorem reference_input {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendIncomingBuild.input (reference destination physical).core=input destination physical := by
  cases destination <;> rfl

theorem ingress_erasure {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth)
    (source : WordHashCallerIngress.Input dataWidth) :
    WordHashPhysicalCaller.ingress source WordHashCallerIngress.program (reference destination physical).core=
      WordHashPhysicalCaller.ingress source WordHashCallerIngress.program physical.core := by
  unfold WordHashPhysicalCaller.ingress
  rw [WordHashCommonBackendStagingErasure.store_override,WordHashCommonBackendStagingErasure.store_override]
  cases destination <;> rfl

theorem refresh_erasure {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendBankFront.expected destination true (input destination physical) (reference destination physical).core=
      WordHashPhysicalBank.refresh (WordHashCommonBackendControlInit.frame physical.core) destination
        (value physical (headCounter destination)) (value physical (liveCounter destination))
        (WordHashCommonBackendArgumentStage.scratch physical.core) physical.core := by
  change WordHashPhysicalABI.raw (WordHashABIBank.refreshCode destination)
    (WordHashPhysicalCaller.raw WordHashInteriorPorts.loadCode
      (WordHashPhysicalCaller.ingress (input destination physical) WordHashCallerIngress.program (reference destination physical).core))=_
  rw [ingress_erasure]
  rfl

end DynamicLexBFS.WordHashCommonBackendControlRefreshStage
