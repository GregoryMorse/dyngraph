module
public import WordHashCommonBackendOwnedCoreTag
public import WordHashCommonBackendOwnedNonMigrating

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCoreBody
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendOwnedCoreResult (Spec addCharge add_charge_correct)

def logicalEdit {dataWidth : Nat} (edit : Edit) (input : Input dataWidth) : WordHashResizeMode.Edit dataWidth :=
  match edit with
  | .put => .put input.value input.next
  | .erase => .erase input.value

def reference {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) : WordHashPhysicalCore.Outcome dataWidth :=
  WordHashPhysicalCore.body base.val input.limit input.frame input.packet (logicalEdit edit input) physical

def outputInput {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) : Input dataWidth :=
  let control:=WordHashPhysicalCore.control input.frame physical
  if input.frame.tag.val=1 then WordHashCommonBackendOwnedMigrating.outputInput base edit input control
  else WordHashCommonBackendOwnedNonMigrating.outputInput base edit input control

def branchCharge {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) : Nat :=
  let control:=WordHashPhysicalCore.control input.frame physical
  if input.frame.tag.val=1 then WordHashCommonBackendOwnedMigrating.charge base edit input control
  else WordHashCommonBackendOwnedNonMigrating.charge base edit input control

def charge {dataWidth : Nat} (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) : Nat := 15+1+branchCharge base edit input physical

theorem migrating_reference (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (input : Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (active : input.frame.tag.val=1) :
    WordHashCommonBackendOwnedMigrating.reference base edit input (WordHashPhysicalCore.control input.frame physical)=
      reference base edit input physical := by
  rw [WordHashCommonBackendOwnedMigrating.reference_exact]
  unfold reference WordHashPhysicalCore.body
  simp only [active,ite_true] <;> cases edit <;> rfl

def select (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (checked : (State dataWidth×Bool)×Nat)
    (ready : Ready dataWidth checked.1.1) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  match checked.1.2 with
  | true =>
    let result:=WordHashCommonBackendOwnedMigrating.run dataWidth base edit checked.1.1 ready hword
    addCharge (checked.2+1) result
  | false =>
    let result:=WordHashCommonBackendOwnedNonMigrating.run dataWidth base edit checked.1.1 ready hword
    addCharge (checked.2+1) result

theorem select_correct (dataWidth : Nat) (base : Word dataWidth) (edit : Edit)
    (checked : (State dataWidth×Bool)×Nat) (ready : Ready dataWidth checked.1.1) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : Rep checked.1.1.current.control (WordHashPhysicalCore.control input.frame physical))
    (cache : Cache dataWidth checked.1.1.current.control.bank.bank.backend) (owned : OwnedRep checked.1.1 input)
    (tested : checked.1.2=WordHashCommonBackendOwnedCoreTag.reference input) (bounded : checked.2≤15) :
    Spec dataWidth (select dataWidth base edit checked ready hword) (reference base edit input physical)
      (outputInput base edit input physical) (charge base edit input physical) := by
  by_cases active : input.frame.tag.val=1
  · have test : checked.1.2=true := tested.trans (by simp only [WordHashCommonBackendOwnedCoreTag.reference,active,decide_true])
    let control:=WordHashPhysicalCore.control input.frame physical
    have child : Spec dataWidth (WordHashCommonBackendOwnedMigrating.run dataWidth base edit checked.1.1 ready hword)
        (WordHashCommonBackendOwnedMigrating.reference base edit input control)
        (WordHashCommonBackendOwnedMigrating.outputInput base edit input control)
        (WordHashCommonBackendOwnedMigrating.charge base edit input control) :=
      WordHashCommonBackendOwnedCoreResult.of_coupled dataWidth _ _ _ _
        (WordHashCommonBackendOwnedMigrating.run_correct_cost dataWidth base edit checked.1.1 ready hword input control h cache owned)
        (WordHashCommonBackendOwnedOutputHeap.migrating_heap dataWidth base edit input control)
    have result:=add_charge_correct dataWidth (checked.2+1) (15+1) _ _ _ _ (Nat.add_le_add_right bounded 1) child
    rw [migrating_reference dataWidth base edit input physical active] at result
    simpa only [select,test,outputInput,charge,branchCharge,active,ite_true] using result
  · have test : checked.1.2=false := tested.trans (by simp only [WordHashCommonBackendOwnedCoreTag.reference,active,decide_false])
    have child:=WordHashCommonBackendOwnedNonMigrating.run_correct_cost dataWidth base edit checked.1.1 ready hword
      input (WordHashPhysicalCore.control input.frame physical) h cache owned
    have result:=add_charge_correct dataWidth (checked.2+1) (15+1) _ _ _ _ (Nat.add_le_add_right bounded 1) child
    have same : WordHashCommonBackendOwnedNonMigrating.reference base edit input
        (WordHashPhysicalCore.control input.frame physical)=reference base edit input physical :=
      WordHashCommonBackendOwnedNonMigrating.reference_body dataWidth base edit input physical active
    rw [same] at result
    simpa only [select,test,outputInput,charge,branchCharge,active,ite_false] using result

theorem select_ready (dataWidth : Nat) (base : Word dataWidth) (edit : Edit)
    (checked : (State dataWidth×Bool)×Nat) (ready : Ready dataWidth checked.1.1) (hword : 7<2^dataWidth) :
    Ready dataWidth (select dataWidth base edit checked ready hword).1.1 := by
  cases flag : checked.1.2 with
  | true =>
    simp only [select,flag]
    rw [(WordHashCommonBackendOwnedCoreResult.add_charge_fields (checked.2+1)
      (WordHashCommonBackendOwnedMigrating.run dataWidth base edit checked.1.1 ready hword)).1]
    exact WordHashCommonBackendOwnedMigrating.run_ready dataWidth base edit checked.1.1 ready hword
  | false =>
    simp only [select,flag]
    rw [(WordHashCommonBackendOwnedCoreResult.add_charge_fields (checked.2+1)
      (WordHashCommonBackendOwnedNonMigrating.run dataWidth base edit checked.1.1 ready hword)).1]
    exact WordHashCommonBackendOwnedNonMigrating.run_ready dataWidth base edit checked.1.1 ready hword

def run (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) : (State dataWidth×Bool)×Nat :=
  let checked:=WordHashCommonBackendOwnedCoreTag.run dataWidth state
  select dataWidth base edit checked (WordHashCommonBackendOwnedCoreTag.run_ready dataWidth state ready) hword

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth)
    (h : Rep state.current.control (WordHashPhysicalCore.control input.frame physical))
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (current : WordHashCommonBackendOwnedCoreTag.Current input physical) :
    Spec dataWidth (run dataWidth base edit state ready hword) (reference base edit input physical)
      (outputInput base edit input physical) (charge base edit input physical) := by
  have hg:=WordHashCommonBackendOwnedCoreTag.run_correct_cost dataWidth state input
    (WordHashPhysicalCore.control input.frame physical) h cache owned current hword
  exact select_correct dataWidth base edit (WordHashCommonBackendOwnedCoreTag.run dataWidth state)
    (WordHashCommonBackendOwnedCoreTag.run_ready dataWidth state ready) hword input physical
    hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2

theorem run_ready (dataWidth : Nat) (base : Word dataWidth) (edit : Edit) (state : State dataWidth)
    (ready : Ready dataWidth state) (hword : 7<2^dataWidth) :
    Ready dataWidth (run dataWidth base edit state ready hword).1.1 :=
  select_ready dataWidth base edit (WordHashCommonBackendOwnedCoreTag.run dataWidth state)
    (WordHashCommonBackendOwnedCoreTag.run_ready dataWidth state ready) hword

end DynamicLexBFS.WordHashCommonBackendOwnedCoreBody
