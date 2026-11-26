module
public import WordHashCommonBackendOwnedOutputHeap
public import WordHashCommonBackendOwnedCoreResult

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedNonMigrating
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendOwnedCoreResult (Spec)

def reference {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalCore.Outcome dataWidth :=
  match edit with
  | .put => WordHashCommonBackendOwnedSinglePut.reference base input physical
  | .erase => WordHashCommonBackendOwnedSingleErase.reference base input physical

def outputInput {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  match edit with
  | .put => WordHashCommonBackendOwnedSinglePut.outputInput base input physical
  | .erase => WordHashCommonBackendOwnedSingleErase.outputInput base input physical

def branchCharge {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  match edit with
  | .put => WordHashCommonBackendOwnedSinglePut.charge base input physical
  | .erase => WordHashCommonBackendOwnedSingleErase.charge base input physical

def branch (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  match edit with
  | .put => WordHashCommonBackendOwnedSinglePut.run dataWidth base state ready hword
  | .erase => WordHashCommonBackendOwnedSingleErase.run dataWidth base state ready hword

theorem branch_correct (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Spec dataWidth (branch dataWidth base edit state ready hword) (reference base edit input physical)
      (outputInput base edit input physical) (branchCharge base edit input physical) := by
  cases edit with
  | put =>
    exact WordHashCommonBackendOwnedCoreResult.of_coupled dataWidth _ _ _ _
      (WordHashCommonBackendOwnedSinglePut.run_correct_cost dataWidth base state ready hword input physical h cache owned)
      (WordHashCommonBackendOwnedOutputHeap.put_heap dataWidth base input physical)
  | erase =>
    exact WordHashCommonBackendOwnedCoreResult.of_coupled dataWidth _ _ _ _
      (WordHashCommonBackendOwnedSingleErase.run_correct_cost dataWidth base state ready hword input physical h cache owned)
      (WordHashCommonBackendOwnedOutputHeap.erase_heap dataWidth base input physical)

theorem branch_ready (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (branch dataWidth base edit state ready hword).1.1 := by
  cases edit with
  | put => exact WordHashCommonBackendOwnedSinglePut.run_ready dataWidth base state ready hword
  | erase => exact WordHashCommonBackendOwnedSingleErase.run_ready dataWidth base state ready hword

def run (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  let result:=branch dataWidth base edit state ready hword
  WordHashCommonBackendOwnedCoreResult.addCharge 1 result

def charge {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat := 1+branchCharge base edit input physical

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Spec dataWidth (run dataWidth base edit state ready hword) (reference base edit input physical)
      (outputInput base edit input physical) (charge base edit input physical) :=
  WordHashCommonBackendOwnedCoreResult.add_charge_correct dataWidth 1 1 _ _ _ _ (Nat.le_refl 1)
    (branch_correct dataWidth base edit state ready hword input physical h cache owned)

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base edit state ready hword).1.1 := by
  change Ready dataWidth (WordHashCommonBackendOwnedCoreResult.addCharge 1
    (branch dataWidth base edit state ready hword)).1.1
  rw [(WordHashCommonBackendOwnedCoreResult.add_charge_fields 1 (branch dataWidth base edit state ready hword)).1]
  exact branch_ready dataWidth base edit state ready hword

theorem reference_body (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (single : input.frame.tag.val≠1) :
    reference base edit input (WordHashPhysicalCore.control input.frame physical)=
      WordHashPhysicalCore.body base.val input.limit input.frame input.packet
        (match edit with | .put => .put input.value input.next | .erase => .erase input.value) physical := by
  cases edit <;> simp only [reference,WordHashPhysicalCore.body,single,ite_false] <;> rfl

end DynamicLexBFS.WordHashCommonBackendOwnedNonMigrating
