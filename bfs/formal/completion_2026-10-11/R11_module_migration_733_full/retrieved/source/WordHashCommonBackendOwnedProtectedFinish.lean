module
public import WordHashCommonBackendOwnedProtectedCall
public import WordHashCommonBackendOwnedCommit

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedProtectedFinish
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendOwnedArguments (Arguments)
open WordHashCommonBackendOwnedMigrating (Edit)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedCoreResult (Spec)

def run (width : Nat) (base : Word width) (kind : Edit) (args : Arguments width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) : (State width×Bool)×Nat :=
  let called:=WordHashCommonBackendOwnedProtectedCall.run width base kind args state ready hword
  let committed:=WordHashCommonBackendOwnedCommit.run width called.1.1
  ((committed.1,called.1.2),called.2+committed.2)

def calledInput {width : Nat} (base : Word width) (kind : Edit) (args : Arguments width)
    (physical : WordHashPhysicalControl.State width) : Input width :=
  WordHashCommonBackendOwnedProtectedCall.outputInput base kind args physical

def finished {width : Nat} (base : Word width) (kind : Edit) (args : Arguments width)
    (physical : WordHashPhysicalControl.State width) : WordHashPhysicalStack.State width :=
  let input:=calledInput base kind args physical
  WordHashPhysicalStep.finish input.limit input.packet input.value input.frame
    (WordHashCommonBackendOwnedProtectedCall.reference base kind args physical).core

def reference {width : Nat} (base : Word width) (kind : Edit) (args : Arguments width)
    (physical : WordHashPhysicalControl.State width) : WordHashPhysicalCore.Outcome width :=
  let result:=finished base kind args physical
  ⟨result,(WordHashFlatABI.view result.store).frame,
    (WordHashCommonBackendOwnedProtectedCall.reference base kind args physical).accepted⟩

def outputInput {width : Nat} (base : Word width) (kind : Edit) (args : Arguments width)
    (physical : WordHashPhysicalControl.State width) : Input width :=
  WordHashCommonBackendIncomingBuild.input (finished base kind args physical)

def charge {width : Nat} (base : Word width) (kind : Edit) (args : Arguments width)
    (physical : WordHashPhysicalControl.State width) : Nat :=
  WordHashCommonBackendOwnedProtectedCall.charge base kind args physical+467+WordHashCommonROMNativeCall.allowance

theorem couple_correct_cost (width : Nat) (called : (State width×Bool)×Nat)
    (committed : State width×Nat) (result : WordHashPhysicalStack.State width) (accepted : Bool)
    (prior extra native : Nat)
    (represented : WordHashCommonBackendCore.CoreRep width committed.1.current.control.bank.bank.backend result)
    (cached : Cache width committed.1.current.control.bank.bank.backend)
    (copied : OwnedRep committed.1 (WordHashCommonBackendIncomingBuild.input result))
    (flag : called.1.2=accepted) (first : called.2≤prior) (last : committed.2≤extra+native) :
    Spec width ((committed.1,called.1.2),called.2+committed.2)
      ⟨result,(WordHashFlatABI.view result.store).frame,accepted⟩
      (WordHashCommonBackendIncomingBuild.input result) (prior+extra+native) := by
  refine ⟨represented,cached,copied,rfl,rfl,flag,?_⟩
  exact Nat.le_trans (Nat.add_le_add first last) (Nat.le_of_eq (Nat.add_assoc prior extra native).symm)

attribute [local irreducible] WordHashCommonBackendOwnedProtectedCall.run WordHashCommonBackendOwnedCommit.run

theorem run_correct_cost (width : Nat) (base : Word width) (kind : Edit) (args : Arguments width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width)
    (oldInput : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state oldInput) :
    Spec width (run width base kind args state ready hword) (reference base kind args physical)
      (outputInput base kind args physical) (charge base kind args physical) := by
  have called:=WordHashCommonBackendOwnedProtectedCall.run_correct_cost width base kind args state ready hword
    oldInput physical h cache owned
  have calledReady:=WordHashCommonBackendOwnedProtectedCall.run_ready width base kind args state ready hword
  have committed:=WordHashCommonBackendOwnedCommit.run_core_correct_cost width
    (WordHashCommonBackendOwnedProtectedCall.run width base kind args state ready hword).1.1 calledReady
    (calledInput base kind args physical) (WordHashCommonBackendOwnedProtectedCall.reference base kind args physical).core
    called.represented called.cached called.owned
  exact couple_correct_cost width
    (WordHashCommonBackendOwnedProtectedCall.run width base kind args state ready hword)
    (WordHashCommonBackendOwnedCommit.run width
      (WordHashCommonBackendOwnedProtectedCall.run width base kind args state ready hword).1.1)
    (finished base kind args physical) (WordHashCommonBackendOwnedProtectedCall.reference base kind args physical).accepted
    (WordHashCommonBackendOwnedProtectedCall.charge base kind args physical) 467 WordHashCommonROMNativeCall.allowance
    committed.1 committed.2.1 committed.2.2.1 called.accepted called.charged committed.2.2.2

theorem run_ready (width : Nat) (base : Word width) (kind : Edit) (args : Arguments width)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    Ready width (run width base kind args state ready hword).1.1 :=
  WordHashCommonBackendOwnedCommit.run_ready width
    (WordHashCommonBackendOwnedProtectedCall.run width base kind args state ready hword).1.1
    (WordHashCommonBackendOwnedProtectedCall.run_ready width base kind args state ready hword)

theorem charge_eq (width : Nat) (base : Word width) (kind : Edit) (args : Arguments width)
    (physical : WordHashPhysicalControl.State width) :
    charge base kind args physical=13739+
      WordHashCommonBackendOwnedCoreCall.charge base kind args
        (WordHashCommonBackendOwnedProtectedCall.savedPhysical base physical)+WordHashCommonROMNativeCall.allowance := by
  unfold charge
  rw [WordHashCommonBackendOwnedProtectedCall.charge_eq]
  exact congrArg (fun count=>count+WordHashCommonROMNativeCall.allowance)
    (Nat.add_right_comm 13272
      (WordHashCommonBackendOwnedCoreCall.charge base kind args
        (WordHashCommonBackendOwnedProtectedCall.savedPhysical base physical)) 467)

end DynamicLexBFS.WordHashCommonBackendOwnedProtectedFinish
