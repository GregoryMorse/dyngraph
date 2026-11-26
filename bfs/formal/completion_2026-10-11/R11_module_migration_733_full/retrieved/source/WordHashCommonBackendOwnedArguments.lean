module
public import WordHashCommonBackendOwnedInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedArguments
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Source Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

structure Arguments (dataWidth : Nat) where
  limit : Word dataWidth
  frame : WordHashFlatControl.Frame dataWidth
  packet : WordHashLookupPacket.Packet dataWidth
  fuel : Word dataWidth
  value : Word dataWidth
  next : Word dataWidth

def input {dataWidth : Nat} (args : Arguments dataWidth) (heap : Word dataWidth→Word dataWidth) : Input dataWidth :=
  ⟨args.limit,args.frame,heap,args.packet,args.fuel,args.value,args.next⟩

def read {dataWidth : Nat} (args : Arguments dataWidth) : Source→Word dataWidth
  | .frame field => WordHashFrameReadProgram.get args.frame field
  | .packet field => WordHashScalarLanguage.get args.packet field
  | .argument .start => args.fuel
  | .argument .capacity => args.value
  | .argument .initialized => args.next
  | .argument .live => args.limit

theorem read_input (dataWidth : Nat) (args : Arguments dataWidth)
    (heap : Word dataWidth→Word dataWidth) (source : Source) :
    WordHashCallerIngress.read (input args heap) source=read args source := by
  cases source with
  | frame field => rfl
  | packet field => rfl
  | argument field => cases field <;> rfl

def plan {dataWidth : Nat} (args : Arguments dataWidth) (source : Source) : WordHashCommonBackendOwnedInput.Operand :=
  .current (.literal (read args source).val)

theorem plan_meaning (dataWidth : Nat) (args : Arguments dataWidth) (source : Source)
    (oldInput : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (heap : Word dataWidth→Word dataWidth) :
    WordHashCommonBackendOwnedInput.meaning (plan args source) oldInput physical=
      WordHashCallerIngress.read (input args heap) source := by
  rw [read_input]
  change word dataWidth (read args source).val=read args source
  exact Fin.ext (WordHashLookupPacket.word_value dataWidth (read args source).val (read args source).isLt)

def prepare (dataWidth : Nat) (args : Arguments dataWidth) (state : State dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedInput.produce dataWidth (plan args) state

theorem prepare_correct_cost (dataWidth : Nat) (args : Arguments dataWidth) (state : State dataWidth)
    (oldInput : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state oldInput) :
    Rep (prepare dataWidth args state).1.current.control physical ∧
    Cache dataWidth (prepare dataWidth args state).1.current.control.bank.bank.backend ∧
    OwnedRep (prepare dataWidth args state).1 oldInput ∧
    WordHashCommonBackendIngress.InputRep (prepare dataWidth args state).1.current.control.bank.bank
      (input args physical.core.store.heap) ∧ (prepare dataWidth args state).2≤174 := by
  have result:=WordHashCommonBackendOwnedInput.initialized_values dataWidth (plan args) state oldInput physical h cache owned
  refine ⟨result.1,result.2.1,result.2.2.1,?_,result.2.2.2.2⟩
  intro source
  have value:=result.2.2.2.1 source
  exact value.trans (congrArg (WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget))
    (plan_meaning dataWidth args source oldInput physical physical.core.store.heap))

theorem prepare_ready (dataWidth : Nat) (args : Arguments dataWidth) (state : State dataWidth)
    (ready : WordHashCommonBackendOwnedInput.Ready dataWidth state) :
    WordHashCommonBackendOwnedInput.Ready dataWidth (prepare dataWidth args state).1 := by
  obtain ⟨cache,oldInput,physical,h,owned⟩:=ready
  have result:=prepare_correct_cost dataWidth args state oldInput physical h cache owned
  exact ⟨result.2.1,oldInput,physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedArguments
