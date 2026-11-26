module
public import WordHashCommonBackendOwnedFound
public import WordHashCommonBackendCounterOps

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendContextCounters
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendCounterOps (putCounter)

def reference {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashPhysicalControl.State dataWidth :=
  if destination then {physical with
    newHead:=physical.core.store.registers (.context .initialized),
    newCount:=physical.core.store.registers (.context .live)}
  else {physical with
    oldHead:=physical.core.store.registers (.context .initialized),
    oldCount:=physical.core.store.registers (.context .live)}

theorem reference_core (dataWidth : Nat) (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    (reference destination physical).core=physical.core := by cases destination <;> rfl

theorem reference_counters (dataWidth : Nat) (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    value (reference destination physical) (headCounter destination)=
      (WordHashInteriorStore.context physical.core.store).initialized ∧
    value (reference destination physical) (liveCounter destination)=
      (WordHashInteriorStore.context physical.core.store).live := by
  cases destination <;> exact ⟨rfl,rfl⟩

theorem reference_puts (dataWidth : Nat) (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    putCounter (putCounter physical (headCounter destination) (physical.core.store.registers (.context .initialized)))
      (liveCounter destination)
      ((putCounter physical (headCounter destination) (physical.core.store.registers (.context .initialized))).core.store.registers (.context .live))=
      reference destination physical := by cases destination <;> rfl

def profile (dataWidth : Nat) (destination : Bool) (state : WordHashCommonBackendControlState.State dataWidth) :
    WordHashCommonBackendControlState.State dataWidth×Nat :=
  let head:=WordHashCommonBackendCounterOps.instruction dataWidth (.context .initialized) (headCounter destination) state
  let live:=WordHashCommonBackendCounterOps.instruction dataWidth (.context .live) (liveCounter destination) head.1
  (live.1,head.2+live.2)

theorem profile_refines (dataWidth : Nat) (destination : Bool) (state : WordHashCommonBackendControlState.State dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    Rep (profile dataWidth destination state).1 (reference destination physical) ∧
    Cache dataWidth (profile dataWidth destination state).1.bank.bank.backend ∧
    (profile dataWidth destination state).2≤12 := by
  have hh:=WordHashCommonBackendCounterOps.instruction_refines dataWidth (.context .initialized)
    (headCounter destination) state physical h cache
  have hl:=WordHashCommonBackendCounterOps.instruction_refines dataWidth (.context .live)
    (liveCounter destination)
    (WordHashCommonBackendCounterOps.instruction dataWidth (.context .initialized) (headCounter destination) state).1
    (putCounter physical (headCounter destination) (physical.core.store.registers (.context .initialized))) hh.1 hh.2.1
  change Rep (profile dataWidth destination state).1
    (putCounter (putCounter physical (headCounter destination) (physical.core.store.registers (.context .initialized)))
      (liveCounter destination)
      ((putCounter physical (headCounter destination) (physical.core.store.registers (.context .initialized))).core.store.registers (.context .live))) ∧ _ at hl
  rw [reference_puts] at hl
  exact ⟨hl.1,hl.2.1,Nat.add_le_add hh.2.2 hl.2.2⟩

theorem profile_preserves (dataWidth : Nat) (destination : Bool) (state : WordHashCommonBackendControlState.State dataWidth) :
    (profile dataWidth destination state).1.bank.depth=state.bank.depth ∧
    (profile dataWidth destination state).1.bank.bank.incoming=state.bank.bank.incoming ∧
    (profile dataWidth destination state).1.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  have hh:=WordHashCommonBackendCounterOps.instruction_preserves dataWidth (.context .initialized) (headCounter destination) state
  have hl:=WordHashCommonBackendCounterOps.instruction_preserves dataWidth (.context .live) (liveCounter destination)
    (WordHashCommonBackendCounterOps.instruction dataWidth (.context .initialized) (headCounter destination) state).1
  exact ⟨hl.1.trans hh.1,hl.2.1.trans hh.2.1,hl.2.2.trans hh.2.2⟩

def run (dataWidth : Nat) (destination : Bool) (state : State dataWidth) : State dataWidth×Nat :=
  let recorded:=profile dataWidth destination state.current.control
  let current:=WordHashCommonBackendControlLimit.replaceControl dataWidth state.current recorded
  ({state with current:=current.1},current.2)

theorem run_correct_cost (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth destination state).1.current.control (reference destination physical) ∧
    Cache dataWidth (run dataWidth destination state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth destination state).1 input ∧ (run dataWidth destination state).2≤12 := by
  have hp:=profile_refines dataWidth destination state.current.control physical h cache
  exact ⟨hp.1,hp.2.1,owned,hp.2.2⟩

theorem run_preserves (dataWidth : Nat) (destination : Bool) (state : State dataWidth) :
    (run dataWidth destination state).1.owned=state.owned ∧
    (run dataWidth destination state).1.current.limit=state.current.limit ∧
    (run dataWidth destination state).1.current.control.bank.depth=state.current.control.bank.depth :=
  ⟨rfl,rfl,(profile_preserves dataWidth destination state.current.control).1⟩

theorem run_ready (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (run dataWidth destination state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth destination state input physical h cache owned
  exact ⟨hp.2.1,input,reference destination physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendContextCounters
