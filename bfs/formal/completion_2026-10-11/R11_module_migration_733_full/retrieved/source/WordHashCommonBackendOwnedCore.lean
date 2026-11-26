module
public import WordHashCommonBackendOwnedCoreBody
public import WordHashCommonBackendOwnedNormalizeEntry

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCore
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendOwnedCoreResult (Spec addCharge add_charge_correct)

theorem entry_ready (dataWidth : Nat) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.current.control.bank.bank.backend) :
    WordHashCommonBackendOwnedInput.Ready dataWidth (WordHashCommonBackendOwnedNormalizeEntry.run dataWidth state).1 := by
  obtain ⟨cache,physical,h⟩:=ready
  exact WordHashCommonBackendOwnedNormalizeEntry.run_ready dataWidth state physical h cache

def run (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.current.control.bank.bank.backend)
    (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  let entered:=WordHashCommonBackendOwnedNormalizeEntry.run dataWidth state
  let result:=WordHashCommonBackendOwnedCoreBody.run dataWidth base edit entered.1
    (entry_ready dataWidth state ready) hword
  addCharge entered.2 result

def reference {dataWidth : Nat} (base : Word dataWidth) (edit : Edit)
    (physical : WordHashPhysicalStack.State dataWidth) : WordHashPhysicalCore.Outcome dataWidth :=
  let input:=WordHashCommonBackendIncomingBuild.input physical
  WordHashPhysicalCore.execute base.val input.limit input.frame input.packet
    (WordHashCommonBackendOwnedCoreBody.logicalEdit edit input) physical

def outputInput {dataWidth : Nat} (base : Word dataWidth) (edit : Edit)
    (physical : WordHashPhysicalStack.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedCoreBody.outputInput base edit
    (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)
    (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core

def charge {dataWidth : Nat} (base : Word dataWidth) (edit : Edit)
    (physical : WordHashPhysicalStack.State dataWidth) : Nat :=
  WordHashCommonBackendOwnedNormalizeEntry.bound+
    WordHashCommonBackendOwnedCoreBody.charge base edit (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core

theorem entry_current (dataWidth : Nat) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendOwnedCoreTag.Current (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core := rfl

theorem entry_control (dataWidth : Nat) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalCore.control
      (WordHashCommonBackendControlInit.frame (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core)
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core=
    WordHashPhysicalCore.control (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical).frame
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core := rfl

theorem body_reference (dataWidth : Nat) (base : Word dataWidth) (edit : Edit)
    (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendOwnedCoreBody.reference base edit (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core=reference base edit physical := by
  have keep:=WordHashCommonBackendOwnedNormalizeEntry.output_preserves_operands dataWidth physical
  change WordHashPhysicalCore.body base.val
      (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical).limit
      (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical).frame
      (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical).packet
      (WordHashCommonBackendOwnedCoreBody.logicalEdit edit (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical))
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core=
    WordHashPhysicalCore.body base.val (WordHashCommonBackendIncomingBuild.input physical).limit
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).frame
      (WordHashCommonBackendIncomingBuild.input physical).packet
      (WordHashCommonBackendOwnedCoreBody.logicalEdit edit (WordHashCommonBackendIncomingBuild.input physical))
      (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core
  rw [keep.1,keep.2.1,WordHashCommonBackendOwnedNormalizeEntry.output_frame]
  cases edit <;> simp only [WordHashCommonBackendOwnedCoreBody.logicalEdit,keep.2.2.2.1,keep.2.2.2.2]

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.current.control.bank.bank.backend) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state.current.control.bank.bank.backend physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) :
    Spec dataWidth (run dataWidth base edit state ready hword) (reference base edit physical)
      (outputInput base edit physical) (charge base edit physical) := by
  have he:=WordHashCommonBackendOwnedNormalizeEntry.run_correct_cost dataWidth state physical h cache
  have control:=he.1
  rw [entry_control] at control
  have hb:=WordHashCommonBackendOwnedCoreBody.run_correct_cost dataWidth base edit
    (WordHashCommonBackendOwnedNormalizeEntry.run dataWidth state).1 (entry_ready dataWidth state ready) hword
    (WordHashCommonBackendOwnedNormalizeEntry.outputInput physical)
    (WordHashCommonBackendOwnedNormalizeEntry.reference physical).core control he.2.1 he.2.2.1
    (entry_current dataWidth physical)
  have result:=add_charge_correct dataWidth (WordHashCommonBackendOwnedNormalizeEntry.run dataWidth state).2
    WordHashCommonBackendOwnedNormalizeEntry.bound _ _ _ _ he.2.2.2 hb
  rw [body_reference dataWidth base edit physical] at result
  exact result

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state.current.control.bank.bank.backend) (hword : 7<2^dataWidth) :
    WordHashCommonBackendOwnedInput.Ready dataWidth (run dataWidth base edit state ready hword).1.1 := by
  change WordHashCommonBackendOwnedInput.Ready dataWidth (addCharge
    (WordHashCommonBackendOwnedNormalizeEntry.run dataWidth state).2
    (WordHashCommonBackendOwnedCoreBody.run dataWidth base edit (WordHashCommonBackendOwnedNormalizeEntry.run dataWidth state).1
      (entry_ready dataWidth state ready) hword)).1.1
  rw [(WordHashCommonBackendOwnedCoreResult.add_charge_fields (WordHashCommonBackendOwnedNormalizeEntry.run dataWidth state).2
    (WordHashCommonBackendOwnedCoreBody.run dataWidth base edit (WordHashCommonBackendOwnedNormalizeEntry.run dataWidth state).1
      (entry_ready dataWidth state ready) hword)).1]
  exact WordHashCommonBackendOwnedCoreBody.run_ready dataWidth base edit
    (WordHashCommonBackendOwnedNormalizeEntry.run dataWidth state).1 (entry_ready dataWidth state ready) hword

end DynamicLexBFS.WordHashCommonBackendOwnedCore
