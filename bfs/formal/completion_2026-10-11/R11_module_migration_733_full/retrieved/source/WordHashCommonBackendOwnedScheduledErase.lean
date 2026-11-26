module
public import WordHashCommonBackendOwnedBatch
public import WordHashCommonBackendOwnedEraseBoth
public import WordHashPhysicalFourStageCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedScheduledErase
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedCallerContext (SameContext)

attribute [local irreducible] WordHashCommonBackendOwnedEraseBoth.run
  WordHashCommonBackendOwnedBatch.run WordHashPhysicalControl.eraseBoth

def erased {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  (WordHashPhysicalControl.eraseBoth base.val input.limit input.frame input.packet input.value physical).state

def afterInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedEraseBoth.outputInput base input physical

theorem erased_context (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : SameContext input (afterInput base input physical) := by
  have first:=WordHashCommonBackendOwnedCallerContext.erase_output_context dataWidth base false
    WordHashCommonBackendOwnedDualSuccess.retainedKey input physical
  have second:=WordHashCommonBackendOwnedCallerContext.erase_output_context dataWidth base true
    WordHashCommonBackendOwnedDualSuccess.retainedKey
    (WordHashCommonBackendOwnedEraseBoth.firstInput base input physical)
    (WordHashCommonBackendOwnedEraseBoth.first base input physical)
  change SameContext input (WordHashCommonBackendOwnedEraseBoth.firstInput base input physical) at first
  change SameContext (WordHashCommonBackendOwnedEraseBoth.firstInput base input physical)
    (afterInput base input physical) at second
  exact ⟨second.1.trans first.1,second.2.1.trans first.2.1,second.2.2.trans first.2.2⟩

def reference {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.Outcome dataWidth :=
  let after:=afterInput base input physical
  ⟨WordHashPhysicalBatchStages.stages base.val after.limit after.frame after.packet 4 (erased base input physical),true⟩

theorem reference_exact (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (hword : 7<2^dataWidth) :
    reference base input physical=WordHashPhysicalSchedule.erase base.val input.limit input.frame input.packet
      input.value physical := by
  unfold reference
  dsimp only
  rw [WordHashCommonBackendOwnedBatch.stages_same_context dataWidth base 4 input (afterInput base input physical)
    (erased base input physical) (erased_context dataWidth base input physical)]
  rw [WordHashPhysicalFourStageCore.erase_eq dataWidth base.val input.limit input.frame input.packet
    input.value physical (by omega)]
  rfl

def outputInput {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedBatch.outputInput base 4 (afterInput base input physical) (erased base input physical)

def charge {dataWidth : Nat} (base : Word dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendOwnedEraseBoth.charge base input physical+
    WordHashCommonBackendOwnedBatch.charge base 4 (afterInput base input physical) (erased base input physical)+1

def finish (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth)
    (removed : State dataWidth×Nat) (ready : Ready dataWidth removed.1) : (State dataWidth×Bool)×Nat :=
  WordHashCommonBackendOwnedDualResult.tag dataWidth true removed.2
    (WordHashCommonBackendOwnedBatch.run dataWidth base hword 4 removed.1 ready)

theorem finish_correct_cost (dataWidth : Nat) (base : Word dataWidth) (hword : 7<2^dataWidth)
    (removed : State dataWidth×Nat) (ready : Ready dataWidth removed.1) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (prior : Nat)
    (h : Rep removed.1.current.control physical)
    (cache : Cache dataWidth removed.1.current.control.bank.bank.backend) (owned : OwnedRep removed.1 input)
    (bounded : removed.2≤prior) :
    Rep (finish dataWidth base hword removed ready).1.1.current.control
      (WordHashPhysicalBatchStages.stages base.val input.limit input.frame input.packet 4 physical) ∧
    Cache dataWidth (finish dataWidth base hword removed ready).1.1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth base hword removed ready).1.1 (WordHashCommonBackendOwnedBatch.outputInput base 4 input physical) ∧
    (finish dataWidth base hword removed ready).1.2=true ∧
    (finish dataWidth base hword removed ready).2≤prior+WordHashCommonBackendOwnedBatch.charge base 4 input physical+1 := by
  have hb:=WordHashCommonBackendOwnedBatch.run_correct_cost dataWidth base hword 4 removed.1 ready
    input physical h cache owned
  exact WordHashCommonBackendOwnedDualResult.tag_correct_cost dataWidth true removed.2 prior
    (WordHashCommonBackendOwnedBatch.run dataWidth base hword 4 removed.1 ready)
    (WordHashCommonBackendOwnedBatch.outputInput base 4 input physical)
    (WordHashPhysicalBatchStages.stages base.val input.limit input.frame input.packet 4 physical)
    (WordHashCommonBackendOwnedBatch.charge base 4 input physical) bounded hb

def run (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  finish dataWidth base hword (WordHashCommonBackendOwnedEraseBoth.run dataWidth base state ready hword)
    (WordHashCommonBackendOwnedEraseBoth.run_ready dataWidth base state ready hword)

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth base state ready hword).1.1.current.control
      (WordHashPhysicalSchedule.erase base.val input.limit input.frame input.packet input.value physical).state ∧
    Cache dataWidth (run dataWidth base state ready hword).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth base state ready hword).1.1 (outputInput base input physical) ∧
    (run dataWidth base state ready hword).1.2=
      (WordHashPhysicalSchedule.erase base.val input.limit input.frame input.packet input.value physical).accepted ∧
    (run dataWidth base state ready hword).2≤charge base input physical := by
  have he:=WordHashCommonBackendOwnedEraseBoth.run_correct_cost dataWidth base state ready hword input physical h cache owned
  have hf:=finish_correct_cost dataWidth base hword (WordHashCommonBackendOwnedEraseBoth.run dataWidth base state ready hword)
    (WordHashCommonBackendOwnedEraseBoth.run_ready dataWidth base state ready hword)
    (afterInput base input physical) (erased base input physical)
    (WordHashCommonBackendOwnedEraseBoth.charge base input physical) he.1 he.2.1 he.2.2.1 he.2.2.2
  change Rep _ (reference base input physical).state ∧ _ ∧ _ ∧ _=(reference base input physical).accepted ∧ _ at hf
  rw [reference_exact dataWidth base input physical hword] at hf
  exact hf

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base state ready hword).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth base state ⟨cache,input,physical,h,owned⟩ hword input physical h cache owned
  exact ⟨hp.2.1,outputInput base input physical,
    (WordHashPhysicalSchedule.erase base.val input.limit input.frame input.packet input.value physical).state,
    hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedScheduledErase
