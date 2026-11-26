module
public import WordHashCommonBackendCounterOps

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCounterResult
open WordHashCommonBackendControlState (Counter State Rep)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterOps (putCounter)

def headCounter (destination : Bool) : Counter := if destination then .newHead else .oldHead
def liveCounter (destination : Bool) : Counter := if destination then .newCount else .oldCount

def reference {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashPhysicalControl.State dataWidth :=
  if destination then
    {physical with
      newHead:=WordHashPhysicalErase.headCount physical.core,
      newCount:=WordHashPhysicalErase.liveCount physical.core}
  else
    {physical with
      oldHead:=WordHashPhysicalErase.headCount physical.core,
      oldCount:=WordHashPhysicalErase.liveCount physical.core}

theorem reference_core {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    (reference destination physical).core=physical.core := by
  cases destination <;> rfl

theorem reference_puts {dataWidth : Nat} (destination : Bool) (physical : WordHashPhysicalControl.State dataWidth) :
    putCounter (putCounter physical (headCounter destination) (WordHashPhysicalErase.headCount physical.core))
      (liveCounter destination) (WordHashPhysicalErase.liveCount
        (putCounter physical (headCounter destination) (WordHashPhysicalErase.headCount physical.core)).core)=
      reference destination physical := by
  cases destination <;> rfl

def profile (dataWidth : Nat) (destination : Bool) (state : State dataWidth) : State dataWidth×Nat :=
  let head:=WordHashCommonBackendCounterOps.instruction dataWidth (.packet true .nodeTag) (headCounter destination) state
  let live:=WordHashCommonBackendCounterOps.instruction dataWidth (.packet true .fuel) (liveCounter destination) head.1
  (live.1,head.2+live.2)

theorem profile_refines (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    Rep (profile dataWidth destination state).1 (reference destination physical) ∧
    Cache dataWidth (profile dataWidth destination state).1.bank.bank.backend ∧
    (profile dataWidth destination state).2≤12 := by
  have hh:=WordHashCommonBackendCounterOps.instruction_refines dataWidth (.packet true .nodeTag)
    (headCounter destination) state physical h cache
  have hl:=WordHashCommonBackendCounterOps.instruction_refines dataWidth (.packet true .fuel)
    (liveCounter destination) (WordHashCommonBackendCounterOps.instruction dataWidth (.packet true .nodeTag) (headCounter destination) state).1
    (putCounter physical (headCounter destination) (WordHashPhysicalErase.headCount physical.core)) hh.1 hh.2.1
  change Rep (profile dataWidth destination state).1
    (putCounter (putCounter physical (headCounter destination) (WordHashPhysicalErase.headCount physical.core))
      (liveCounter destination) (WordHashPhysicalErase.liveCount
        (putCounter physical (headCounter destination) (WordHashPhysicalErase.headCount physical.core)).core)) ∧ _ at hl
  rw [reference_puts] at hl
  exact ⟨hl.1,hl.2.1,Nat.add_le_add hh.2.2 hl.2.2⟩

theorem profile_preserves (dataWidth : Nat) (destination : Bool) (state : State dataWidth) :
    (profile dataWidth destination state).1.bank.depth=state.bank.depth ∧
    (profile dataWidth destination state).1.bank.bank.incoming=state.bank.bank.incoming ∧
    (profile dataWidth destination state).1.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  have hh:=WordHashCommonBackendCounterOps.instruction_preserves dataWidth (.packet true .nodeTag) (headCounter destination) state
  have hl:=WordHashCommonBackendCounterOps.instruction_preserves dataWidth (.packet true .fuel) (liveCounter destination)
    (WordHashCommonBackendCounterOps.instruction dataWidth (.packet true .nodeTag) (headCounter destination) state).1
  exact ⟨hl.1.trans hh.1,hl.2.1.trans hh.2.1,hl.2.2.trans hh.2.2⟩

def bootThenRecord (dataWidth : Nat) (destination : Bool) (state : State dataWidth) : State dataWidth×Nat :=
  let booted:=WordHashCommonBackendControlInit.boot dataWidth state
  let recorded:=profile dataWidth destination booted.1
  (recorded.1,booted.2+recorded.2)

theorem bootThenRecord_refines (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.bank.bank.backend physical)
    (cache : Cache dataWidth state.bank.bank.backend) :
    Rep (bootThenRecord dataWidth destination state).1
      (reference destination (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical)) ∧
    Cache dataWidth (bootThenRecord dataWidth destination state).1.bank.bank.backend ∧
    (bootThenRecord dataWidth destination state).2≤36 := by
  have hb:=WordHashCommonBackendControlInit.initialize_refines dataWidth state physical h cache
  have hr:=profile_refines dataWidth destination (WordHashCommonBackendControlInit.boot dataWidth state).1
    (WordHashPhysicalCore.control (WordHashCommonBackendControlInit.frame physical) physical) hb.1 hb.2.1
  exact ⟨hr.1,hr.2.1,Nat.add_le_add hb.2.2 hr.2.2⟩

theorem bootThenRecord_preserves (dataWidth : Nat) (destination : Bool) (state : State dataWidth) :
    (bootThenRecord dataWidth destination state).1.bank.depth=state.bank.depth ∧
    (bootThenRecord dataWidth destination state).1.bank.bank.incoming=state.bank.bank.incoming ∧
    (bootThenRecord dataWidth destination state).1.bank.bank.backend.extra .address=state.bank.bank.backend.extra .address := by
  have hb:=WordHashCommonBackendControlInit.initialize_preserves dataWidth state
  have hr:=profile_preserves dataWidth destination (WordHashCommonBackendControlInit.boot dataWidth state).1
  exact ⟨hr.1.trans hb.1,hr.2.1.trans hb.2.1,hr.2.2.trans hb.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCounterResult
