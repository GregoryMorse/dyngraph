module
public import WordHashCommonBackendOwnedSelectedHash
public import WordHashCommonBackendOwnedErase
public import WordHashPhysicalFrameNormalization

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedControlErase
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendOwnedMaterialized (selectedFrame)
open WordHashCommonBackendOwnedEraseUnlink (Stable)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedRefresh.run WordHashCommonBackendOwnedSelectedHash.run
  WordHashCommonBackendOwnedErase.finish

def preparedReference {dataWidth : Nat} (destination : Bool) (key : Operand) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedSelectedHash.reference destination key input
    (WordHashCommonBackendOwnedRefresh.reference destination input physical)

def reference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendOwnedInside.reference base destination input (preparedReference destination key input physical)

def outputInput {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedInside.outputInput base destination input (preparedReference destination key input physical)

theorem prepared_core (dataWidth : Nat) (destination : Bool) (key : Operand) (stable : Stable key)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (preparedReference destination key input physical).core=
      WordHashPhysicalBank.hashed input.limit (selectedFrame destination input physical) destination input.packet
        (WordHashControlFrames.live (selectedFrame destination input physical) destination)
        (meaning key input physical) (WordHashLookupPacket.word dataWidth 0) .value
        (WordHashCommonBackendOwnedRefresh.reference destination input physical).core := by
  simp only [preparedReference,WordHashCommonBackendOwnedSelectedHash.reference,
    WordHashCommonBackendOwnedEraseUnlink.selected_after_refresh,
    WordHashCommonBackendOwnedEraseUnlink.stable_meaning dataWidth destination key stable input physical]

theorem reference_core (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (stable : Stable key) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (reference base destination key input physical).core=
      (WordHashPhysicalControl.erase base.val input.limit input.frame destination
        (value physical (headCounter destination)) (value physical (liveCounter destination))
        input.packet (meaning key input physical) physical.core).state := by
  let prepared:=preparedReference destination key input physical
  let bank : WordHashHeapPut.State dataWidth:=
    ⟨physical.core.store.heap,value physical (headCounter destination),value physical (liveCounter destination)⟩
  have hi:=WordHashCommonBackendOwnedInside.reference_core dataWidth base destination input prepared
  have hn:=WordHashPhysicalFrameNormalization.inside_frame_update dataWidth base.val input.limit input.frame
    destination bank input.packet prepared.core
  have he:=hi.trans hn.symm
  change (reference base destination key input physical).core=
    WordHashPhysicalErase.inside base.val input.limit (selectedFrame destination input physical)
      destination input.packet prepared.core at he
  unfold WordHashPhysicalControl.erase
  dsimp only
  rw [WordHashPhysicalErase.erase_outcome_state]
  unfold WordHashPhysicalErase.erase
  simp only [WordHashCommonBackendOwnedEraseUnlink.refresh_frame]
  simpa only [prepared,prepared_core dataWidth destination key stable input physical,
    WordHashCommonBackendOwnedRefresh.reference] using he

theorem reference_counters (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (stable : Stable key) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    let outcome:=WordHashPhysicalControl.erase base.val input.limit input.frame destination
      (value physical (headCounter destination)) (value physical (liveCounter destination))
      input.packet (meaning key input physical) physical.core
    value (reference base destination key input physical) (headCounter destination)=outcome.heads ∧
    value (reference base destination key input physical) (liveCounter destination)=outcome.lives := by
  let prepared:=preparedReference destination key input physical
  let bank : WordHashHeapPut.State dataWidth:=
    ⟨physical.core.store.heap,value physical (headCounter destination),value physical (liveCounter destination)⟩
  have hi:=WordHashCommonBackendOwnedInside.reference_counters dataWidth base destination input prepared
  have hn:=WordHashPhysicalFrameNormalization.inside_outcome_frame_update dataWidth base.val input.limit input.frame
    destination bank input.packet prepared.core
  have heads:=congrArg (fun result : WordHashPhysicalErase.Outcome dataWidth=>result.heads) hn
  have lives:=congrArg (fun result : WordHashPhysicalErase.Outcome dataWidth=>result.lives) hn
  have he:=And.intro (hi.1.trans heads.symm) (hi.2.trans lives.symm)
  change value (reference base destination key input physical) (headCounter destination)=
      (WordHashPhysicalErase.insideOutcome base.val input.limit (selectedFrame destination input physical) destination input.packet prepared.core).heads ∧
    value (reference base destination key input physical) (liveCounter destination)=
      (WordHashPhysicalErase.insideOutcome base.val input.limit (selectedFrame destination input physical) destination input.packet prepared.core).lives at he
  unfold WordHashPhysicalControl.erase
  dsimp only
  unfold WordHashPhysicalErase.eraseOutcome
  simp only [WordHashCommonBackendOwnedEraseUnlink.refresh_frame]
  simpa only [prepared,prepared_core dataWidth destination key stable input physical,
    WordHashCommonBackendOwnedRefresh.reference] using he

def refreshBound : Nat := 174+(474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)

def stageCharge {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  (174+WordHashCommonBackendOwnedHashed.bodyBound)+WordHashCommonBackendOwnedInside.charge base destination input
    (WordHashCommonBackendOwnedSelectedHash.reference destination key input physical)

def charge {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (key : Operand)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  refreshBound+stageCharge base destination key input (WordHashCommonBackendOwnedRefresh.reference destination input physical)

def finish (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (refreshed : State dataWidth×Nat) (ready : Ready dataWidth refreshed.1) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  let hashed:=WordHashCommonBackendOwnedSelectedHash.run dataWidth destination key refreshed.1 ready
  let hashedReady:=WordHashCommonBackendOwnedSelectedHash.run_ready dataWidth destination key refreshed.1 ready
  WordHashCommonBackendOwnedErase.addResult dataWidth refreshed.2
    (WordHashCommonBackendOwnedErase.finish dataWidth base destination hashed hashedReady hword)

theorem finish_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (refreshed : State dataWidth×Nat) (ready : Ready dataWidth refreshed.1) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep refreshed.1.current.control physical) (cache : Cache dataWidth refreshed.1.current.control.bank.bank.backend)
    (owned : OwnedRep refreshed.1 input) (prior : Nat) (hc : refreshed.2≤prior) :
    Rep (finish dataWidth base destination key refreshed ready hword).1.current.control
      (WordHashCommonBackendOwnedInside.reference base destination input
        (WordHashCommonBackendOwnedSelectedHash.reference destination key input physical)) ∧
    Cache dataWidth (finish dataWidth base destination key refreshed ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth base destination key refreshed ready hword).1
      (WordHashCommonBackendOwnedInside.outputInput base destination input
        (WordHashCommonBackendOwnedSelectedHash.reference destination key input physical)) ∧
    (finish dataWidth base destination key refreshed ready hword).2≤prior+stageCharge base destination key input physical := by
  let hashed:=WordHashCommonBackendOwnedSelectedHash.run dataWidth destination key refreshed.1 ready
  let hashedReady:=WordHashCommonBackendOwnedSelectedHash.run_ready dataWidth destination key refreshed.1 ready
  have hh:=WordHashCommonBackendOwnedSelectedHash.run_correct_cost dataWidth destination key refreshed.1 ready
    input physical h cache owned
  have hi:=WordHashCommonBackendOwnedErase.finish_correct_cost dataWidth base destination hashed hashedReady hword input
    (WordHashCommonBackendOwnedSelectedHash.reference destination key input physical) hh.1 hh.2.1 hh.2.2.1 _ hh.2.2.2
  exact WordHashCommonBackendOwnedErase.add_result_correct dataWidth refreshed.2 prior
    (WordHashCommonBackendOwnedErase.finish dataWidth base destination hashed hashedReady hword) _ _ _ hc hi

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : State dataWidth×Nat :=
  finish dataWidth base destination key (WordHashCommonBackendOwnedRefresh.run dataWidth destination state ready)
    (WordHashCommonBackendOwnedRefresh.run_ready dataWidth destination state ready) hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth base destination key state ready hword).1.current.control (reference base destination key input physical) ∧
    Cache dataWidth (run dataWidth base destination key state ready hword).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base destination key state ready hword).1 (outputInput base destination key input physical) ∧
    (run dataWidth base destination key state ready hword).2≤charge base destination key input physical := by
  have hr:=WordHashCommonBackendOwnedRefresh.run_correct_cost dataWidth destination state ready input physical h cache owned
  exact finish_correct_cost dataWidth base destination key (WordHashCommonBackendOwnedRefresh.run dataWidth destination state ready)
    (WordHashCommonBackendOwnedRefresh.run_ready dataWidth destination state ready) hword input
    (WordHashCommonBackendOwnedRefresh.reference destination input physical) hr.1 hr.2.1 hr.2.2.1 refreshBound hr.2.2.2

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (key : Operand)
    (state : State dataWidth) (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base destination key state ready hword).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base destination key state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,outputInput base destination key input physical,reference base destination key input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedControlErase
