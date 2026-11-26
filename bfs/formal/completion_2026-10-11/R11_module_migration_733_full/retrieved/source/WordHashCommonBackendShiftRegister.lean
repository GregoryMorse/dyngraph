module
public import WordHashCommonBackendLeftShift
public import WordHashCommonBackendOperandPair

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendShiftRegister
open WordHashLookupPacket (Word word)
open WordHashCommonBackendMachine (State execute)
open WordHashCommonBackendRepresentation (Rep Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendPairGuard (meaning)
open WordHashInteriorUnlinkCost (Source)
open WordHashCommonROMLayout (layout budget)

inductive Direction where
  | left
  | right

def value {dataWidth : Nat} (direction : Direction) (left amount : Word dataWidth) : Word dataWidth :=
  match direction with
  | .left => word dataWidth (left.val*2^amount.val)
  | .right => word dataWidth (left.val/2^amount.val)

def shifted (dataWidth : Nat) (direction : Direction) (state : State dataWidth) : State dataWidth×Nat :=
  match direction with
  | .left => WordHashCommonBackendLeftShift.suffix dataWidth state
  | .right => WordHashCommonBackendShift.suffix dataWidth state

theorem shifted_correct_cost (dataWidth : Nat) (direction : Direction) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (left amount : Word dataWidth)
    (h : Rep dataWidth state reference) (cache : Cache dataWidth state)
    (hx : state.machine.core.registers .x=WordHashCommonRAM.data (layout dataWidth budget) left)
    (hy : state.machine.core.registers .y=WordHashCommonRAM.data (layout dataWidth budget) amount) :
    Rep dataWidth (shifted dataWidth direction state).1
      (WordHashCommonBackendWrites.referencePut reference .value (value direction left amount)) ∧
    Cache dataWidth (shifted dataWidth direction state).1 ∧ (shifted dataWidth direction state).2≤4 := by
  cases direction with
  | left =>
    have result:=WordHashCommonBackendLeftShift.suffix_refines dataWidth state reference left amount h cache hx hy
    have count:=WordHashCommonBackendLeftShift.suffix_count dataWidth state
    exact ⟨result.1,result.2,by change (WordHashCommonBackendLeftShift.suffix dataWidth state).2≤4;omega⟩
  | right =>
    have result:=WordHashCommonBackendShift.suffix_refines dataWidth state reference left amount h cache hx hy
    have count:=WordHashCommonBackendShift.suffix_count dataWidth state
    exact ⟨result.1,result.2,by change (WordHashCommonBackendShift.suffix dataWidth state).2≤4;omega⟩

def run (dataWidth : Nat) (direction : Direction) (left amount : Source)
    (destination : WordHashCallerIR.Location) (state : State dataWidth) : State dataWidth×Nat :=
  let loaded:=WordHashCommonBackendOperandPair.run dataWidth left amount state
  let moved:=shifted dataWidth direction loaded.1
  let written:=execute (WordHashCommonBackendActions.writeRegister dataWidth destination) moved.1
  (written.1,loaded.2+moved.2+written.2+1)

def reference {dataWidth : Nat} (direction : Direction) (left amount : Source)
    (destination : WordHashCallerIR.Location) (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalStack.State dataWidth :=
  {physical with store:=(WordHashFlatCaller.write physical.store destination
    (value direction (meaning left physical) (meaning amount physical)))}

theorem run_correct_cost (dataWidth : Nat) (direction : Direction) (left amount : Source)
    (destination : WordHashCallerIR.Location) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical)
    (cache : Cache dataWidth state) :
    CoreRep dataWidth (run dataWidth direction left amount destination state).1
      (reference direction left amount destination physical) ∧
    Cache dataWidth (run dataWidth direction left amount destination state).1 ∧
    (run dataWidth direction left amount destination state).2≤24 := by
  have loaded:=WordHashCommonBackendOperandPair.run_correct_cost dataWidth left amount state physical h cache
  have moved:=shifted_correct_cost dataWidth direction
    (WordHashCommonBackendOperandPair.run dataWidth left amount state).1
    ⟨physical,meaning left physical,meaning amount physical⟩ (meaning left physical) (meaning amount physical)
    loaded.1 loaded.2.1 loaded.2.2.1 loaded.2.2.2.1
  have written:=WordHashCommonBackendAtomic.write_register_refines dataWidth destination
    (shifted dataWidth direction (WordHashCommonBackendOperandPair.run dataWidth left amount state).1).1
    _ moved.1 moved.2.1
  refine ⟨WordHashCommonBackendCore.full_core dataWidth _ _ written.1,written.2,?_⟩
  have writeCount:=WordHashCommonBackendActions.write_register_count dataWidth destination
    (shifted dataWidth direction (WordHashCommonBackendOperandPair.run dataWidth left amount state).1).1
  have loadCount:=loaded.2.2.2.2
  have shiftCount:=moved.2.2
  change (WordHashCommonBackendOperandPair.run dataWidth left amount state).2+
    (shifted dataWidth direction (WordHashCommonBackendOperandPair.run dataWidth left amount state).1).2+
    (execute (WordHashCommonBackendActions.writeRegister dataWidth destination)
      (shifted dataWidth direction (WordHashCommonBackendOperandPair.run dataWidth left amount state).1).1).2+1≤24
  omega

theorem run_ready (dataWidth : Nat) (direction : Direction) (left amount : Source)
    (destination : WordHashCallerIR.Location) (state : State dataWidth)
    (ready : WordHashCommonBackendCore.Ready dataWidth state) :
    WordHashCommonBackendCore.Ready dataWidth (run dataWidth direction left amount destination state).1 := by
  obtain ⟨cache,physical,h⟩:=ready
  have result:=run_correct_cost dataWidth direction left amount destination state physical h cache
  exact ⟨result.2.1,reference direction left amount destination physical,result.1⟩

end DynamicLexBFS.WordHashCommonBackendShiftRegister
