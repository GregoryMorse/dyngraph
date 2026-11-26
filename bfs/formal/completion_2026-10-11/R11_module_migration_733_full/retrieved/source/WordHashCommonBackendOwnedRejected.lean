module
public import WordHashCommonBackendOwnedRawCaller
public import WordHashCommonBackendOwnedCoreResult
public import WordHashPhysicalStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedRejected
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedCoreResult (Spec)
open WordHashCallerIngress (Input)

def reject {S : Type} (restored : S×Nat) : (S×Bool)×Nat := ((restored.1,false),restored.2+1)

theorem reject_fields {S : Type} (restored : S×Nat) :
    (reject restored).1.1=restored.1 ∧ (reject restored).1.2=false ∧ (reject restored).2=restored.2+1 :=
  ⟨rfl,rfl,rfl⟩

def run (width : Nat) (state : State width) : (State width×Bool)×Nat :=
  let restored:=WordHashCommonBackendOwnedRawCaller.captured width .restore state
  reject restored

def reference {width : Nat} (physical : WordHashPhysicalControl.State width) : WordHashPhysicalCore.Outcome width :=
  WordHashPhysicalStep.publish (WordHashCommonBackendOwnedRawCaller.reference .restore physical).core false

def outputInput {width : Nat} (physical : WordHashPhysicalControl.State width) : Input width :=
  WordHashCommonBackendOwnedRawCaller.outputInput .restore physical

def bound : Nat := WordHashCommonROMNativeCall.allowance+203+1

attribute [local irreducible] WordHashCommonBackendOwnedRawCaller.captured

theorem run_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Spec width (run width state) (reference physical) (outputInput physical) bound := by
  let copied:=WordHashCommonBackendOwnedRawCaller.captured width .restore state
  have restored:=WordHashCommonBackendOwnedRawCaller.captured_correct_cost width .restore state input physical h cache owned
  have fields:=reject_fields copied
  refine ⟨?_,?_,?_,WordHashCommonBackendOwnedRawCaller.output_frame width .restore physical,
    WordHashCommonBackendOwnedRawCaller.output_heap width .restore physical,?_,?_⟩
  · change WordHashCommonBackendCore.CoreRep width (reject copied).1.1.current.control.bank.bank.backend _
    rw [fields.1];exact restored.1.1
  · change Cache width (reject copied).1.1.current.control.bank.bank.backend
    rw [fields.1];exact restored.2.1
  · change OwnedRep (reject copied).1.1 _
    rw [fields.1];exact restored.2.2.1
  · exact fields.2.1
  · change (reject copied).2≤bound
    rw [fields.2.2]
    exact Nat.add_le_add_right restored.2.2.2 1

theorem run_ready (width : Nat) (state : State width) (ready : Ready width state) :
    Ready width (run width state).1.1 :=
  WordHashCommonBackendOwnedRawCaller.captured_ready width .restore state ready

theorem reference_dispatch (width : Nat) (base : Nat) (limit : WordHashLookupPacket.Word width)
    (scratch : WordHashLookupPacket.Packet width) (edit : WordHashResizeMode.Edit width)
    (raw : WordHashLookupPacket.Word width) (physical : WordHashPhysicalControl.State width) :
    reference physical=WordHashPhysicalStep.dispatch base limit scratch edit raw ⟨physical.core,none⟩ := rfl

end DynamicLexBFS.WordHashCommonBackendOwnedRejected
