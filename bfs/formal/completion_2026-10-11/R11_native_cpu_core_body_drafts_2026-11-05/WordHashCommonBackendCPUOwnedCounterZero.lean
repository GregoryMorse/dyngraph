module
public import WordHashCommonBackendCPUOwnedTransfer
public import WordHashCommonBackendOwnedCounterZero

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedCounterZero
open WordHashLookupPacket (Word word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendControlState (Counter value)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def code (dataWidth : Nat) (counter : Counter) : WordHashCommonPrimitive.Program (layout dataWidth budget) :=
  WordHashCommonPrimitive.block [
    .literal .x (WordHashCommonBackendCPUStorage.address dataWidth (WordHashCommonBackendCPUInputLowering.counterRegister counter)),
    .load .y .x,.literal .z (WordHashCommonRAM.data (layout dataWidth budget) (word dataWidth 0))]

def raw (dataWidth : Nat) (counter : Counter) (state : Live dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) × Bool :=
  let next:=WordHashCommonPrimitive.run (code dataWidth counter) state.val.core
  ({state.val with core:=next},WordHashCommonPrimitive.compare .equal (next.registers .y) (next.registers .z))

def profile (dataWidth : Nat) (counter : Counter) (state : Live dataWidth) : (WordHashCommonMetadataMachine.State (layout dataWidth budget) × Bool) × Nat :=
  let next:=WordHashCommonPrimitive.execute (code dataWidth counter) state.val.core
  (({state.val with core:=next.1},WordHashCommonPrimitive.compare .equal (next.1.registers .y) (next.1.registers .z)),next.2.length+1)

theorem memory_same (dataWidth : Nat) (counter : Counter) (state : Live dataWidth) :
    (profile dataWidth counter state).1.1.core.memory=state.val.core.memory := rfl

theorem count (dataWidth : Nat) (counter : Counter) (state : Live dataWidth) : (profile dataWidth counter state).2=4 := rfl

theorem erasure (dataWidth : Nat) (counter : Counter) (state : Live dataWidth) : (profile dataWidth counter state).1=raw dataWidth counter state := by
  simp only [profile,raw,WordHashCommonPrimitive.execute_erasure]

theorem ready (dataWidth : Nat) (counter : Counter) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth counter state).1 := by
  obtain ⟨view,reference,bank,core,cache⟩:=state.property
  have same:=memory_same dataWidth counter state
  rw [erasure] at same
  exact ⟨view,reference,by rw [same];exact bank,core,cache⟩

def run (dataWidth : Nat) (counter : Counter) (state : Live dataWidth) : Live dataWidth × Bool :=
  (⟨(raw dataWidth counter state).1,ready dataWidth counter state⟩,(raw dataWidth counter state).2)

theorem correct_cost (dataWidth : Nat) (counter : Counter) (state : Live dataWidth) (view : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth counter state).1 input physical ∧ (run dataWidth counter state).2=decide ((value physical counter).val=0) ∧
      (profile dataWidth counter state).2≤4 := by
  have same:=memory_same dataWidth counter state
  rw [erasure] at same
  have actualBank : Rep dataWidth (run dataWidth counter state).1.val.core.memory view := by
    change Rep dataWidth (raw dataWidth counter state).1.core.memory view
    rw [same]
    exact bank
  have observed:=bank.bank (WordHashCommonBackendCPUInputLowering.counterRegister counter)
  change _=view.current.control.counters counter at observed
  have flag : (run dataWidth counter state).2=decide ((value physical counter).val=0) := by
    change WordHashCommonPrimitive.compare .equal
      (state.val.core.memory (WordHashCommonBackendCPUStorage.address dataWidth (WordHashCommonBackendCPUInputLowering.counterRegister counter)))
      (WordHashCommonRAM.data (layout dataWidth budget) (word dataWidth 0))=_
    rw [observed,control.2 counter]
    exact WordHashCommonBackendGuard.compare_data (layout dataWidth budget) .equal (value physical counter) (word dataWidth 0)
  exact ⟨⟨view,actualBank,control,cache,owned⟩,flag,Nat.le_of_eq (count dataWidth counter state)⟩

theorem valid_after (dataWidth : Nat) (counter : Counter) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth counter state).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth counter state view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedCounterZero
