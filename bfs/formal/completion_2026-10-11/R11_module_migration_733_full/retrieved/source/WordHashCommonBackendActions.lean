module
public import WordHashCommonBackendSnapshot

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendActions
open WordHashLookupPacket (Word word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonLayout (width)
open WordHashCommonBackendMachine (State Field Program execute put)
open WordHashCommonBackendSnapshot (Snapshot snapshot)

def atom (dataWidth : Nat) (instruction : WordHashCommonPrimitive.Atom (layout dataWidth budget)) : Program dataWidth :=
  .core (.core (.atom instruction))

def copy (dataWidth : Nat) (source destination : Field) : Program dataWidth :=
  .sequence (.read source .x) (.capture destination .x)

def load (dataWidth : Nat) : Program dataWidth :=
  .sequence (.read .address .x) (.sequence (atom dataWidth (.load .y .x)) (.capture .value .y))

def store (dataWidth : Nat) : Program dataWidth :=
  .sequence (.read .address .x) (.sequence (.read .value .y) (atom dataWidth (.store .x .y)))

def bump (dataWidth : Nat) (up : Bool) (destination : Field) : Program dataWidth :=
  .sequence (.read destination .x)
    (.sequence (atom dataWidth (.literal .z (word (width (layout dataWidth budget)) 1)))
      (.sequence (atom dataWidth (.binary (if up then .add else .subtract) .x .x .z))
        (.sequence (.core (.readMask .z))
          (.sequence (atom dataWidth (.binary .bitAnd .x .x .z)) (.capture destination .x)))))

def registerLoad (dataWidth : Nat) (location : WordHashCallerIR.Location) : WordHashCommonMetadataMachine.Program (layout dataWidth budget) :=
  .sequence (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .x (.register location))
    (.core (.atom (.load .y .x)))

def source (dataWidth : Nat) : WordHashInteriorUnlinkCost.Source → Program dataWidth
  | .register location => .sequence (.core (registerLoad dataWidth location)) (.capture .value .y)
  | .saved field => copy dataWidth (.saved field) .value
  | .cursor => copy dataWidth .cursor .value
  | .literal value => .sequence (.core (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .y (.data value))) (.capture .value .y)

def through (dataWidth : Nat) : Program dataWidth :=
  .sequence (.read .value .y) (atom dataWidth (.store .x .y))

def writeRegister (dataWidth : Nat) (location : WordHashCallerIR.Location) : Program dataWidth :=
  .sequence (.core (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .x (.register location))) (through dataWidth)

theorem copy_snapshot (dataWidth : Nat) (source destination : Field) (state : State dataWidth) :
    snapshot (execute (copy dataWidth source destination) state).1=snapshot (put state destination (state.extra source)) := by
  rfl

theorem copy_count (dataWidth : Nat) (source destination : Field) (state : State dataWidth) :
    (execute (copy dataWidth source destination) state).2=2 := rfl

theorem load_snapshot (dataWidth : Nat) (state : State dataWidth) :
    snapshot (execute (load dataWidth) state).1=
      snapshot (put state .value (state.machine.core.memory (state.extra .address))) := by
  simp [load,atom,execute,WordHashCommonMetadataMachine.execute,
    WordHashCommonPrimitive.execute,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,snapshot,put]

theorem load_count (dataWidth : Nat) (state : State dataWidth) : (execute (load dataWidth) state).2=3 := rfl

theorem store_snapshot (dataWidth : Nat) (state : State dataWidth) :
    snapshot (execute (store dataWidth) state).1=
      {snapshot state with memory:=WordHashCommonRAM.write state.machine.core.memory (state.extra .address) (state.extra .value)} := by
  simp [store,atom,execute,WordHashCommonMetadataMachine.execute,
    WordHashCommonPrimitive.execute,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,snapshot]

theorem store_count (dataWidth : Nat) (state : State dataWidth) : (execute (store dataWidth) state).2=3 := rfl

theorem bump_snapshot (dataWidth : Nat) (up : Bool) (destination : Field) (state : State dataWidth) :
    snapshot (execute (bump dataWidth up destination) state).1=
      snapshot (put state destination (WordHashCommonCode.bitAnd
        (WordHashCommonPrimitive.calculate (if up then .add else .subtract) (state.extra destination)
          (word (width (layout dataWidth budget)) 1)) state.machine.mask)) := by
  simp [bump,atom,execute,WordHashCommonMetadataMachine.execute,WordHashCommonMetadataMachine.run,
    WordHashCommonPrimitive.execute,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,
    WordHashCommonPrimitive.calculate,snapshot,put]

theorem bump_count (dataWidth : Nat) (up : Bool) (destination : Field) (state : State dataWidth) :
    (execute (bump dataWidth up destination) state).2=if up then 6 else 7 := by
  cases up <;> simp only [bump,atom,execute,WordHashCommonMetadataMachine.execute,
    WordHashCommonPrimitive.execute,WordHashCommonPrimitive.events_length,WordHashCommonPrimitive.atomBound,
    List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true] <;> rfl

theorem register_load_facts (dataWidth : Nat) (location : WordHashCallerIR.Location) (state : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.mask=word (width (layout dataWidth budget)) (2^dataWidth-1)) :
    (WordHashCommonMetadataMachine.execute (registerLoad dataWidth location) state).1.core.memory=state.core.memory ∧
    (WordHashCommonMetadataMachine.execute (registerLoad dataWidth location) state).1.core.registers .y=
      state.core.memory (WordHashCommonLayout.registerAddress (layout dataWidth budget) location) ∧
    (WordHashCommonMetadataMachine.execute (registerLoad dataWidth location) state).1.base=state.base ∧
    (WordHashCommonMetadataMachine.execute (registerLoad dataWidth location) state).1.mask=state.mask := by
  have hg:=WordHashCommonFieldGenerator.generated (layout dataWidth budget) .x (.register location) state (by decide) base mask
  rw [WordHashCommonMetadataMachine.execute_erasure]
  simp only [registerLoad,WordHashCommonMetadataMachine.run,WordHashCommonPrimitive.run,
    WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,ite_true]
  exact ⟨hg.1,by rw [hg.1,hg.2.1];rfl,hg.2.2.1,hg.2.2.2⟩

theorem register_load_count (dataWidth : Nat) (location : WordHashCallerIR.Location) (state : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (WordHashCommonMetadataMachine.execute (registerLoad dataWidth location) state).2.length≤4 := by
  have hg:=WordHashCommonFieldGenerator.generation_cost (layout dataWidth budget) .x (.register location) state
  change ((WordHashCommonMetadataMachine.execute (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .x (.register location)) state).2++
    (WordHashCommonPrimitive.execute (.atom (.load .y .x))
      (WordHashCommonMetadataMachine.execute (WordHashCommonFieldGenerator.generate (layout dataWidth budget) .x (.register location)) state).1.core).2).length≤4
  simp only [List.length_append,WordHashCommonPrimitive.execute,WordHashCommonPrimitive.events_length,WordHashCommonPrimitive.atomBound]
  omega

theorem through_snapshot (dataWidth : Nat) (state : State dataWidth) :
    snapshot (execute (through dataWidth) state).1=
      {snapshot state with memory:=WordHashCommonRAM.write state.machine.core.memory (state.machine.core.registers .x) (state.extra .value)} := by
  simp [through,atom,execute,WordHashCommonMetadataMachine.execute,
    WordHashCommonPrimitive.execute,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,snapshot]

theorem through_count (dataWidth : Nat) (state : State dataWidth) : (execute (through dataWidth) state).2=2 := rfl

theorem write_register_snapshot (dataWidth : Nat) (location : WordHashCallerIR.Location) (state : State dataWidth)
    (base : state.machine.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (mask : state.machine.mask=word (width (layout dataWidth budget)) (2^dataWidth-1)) :
    snapshot (execute (writeRegister dataWidth location) state).1=
      {snapshot state with memory:=(WordHashCommonRAM.write state.machine.core.memory
        (WordHashCommonLayout.registerAddress (layout dataWidth budget) location) (state.extra .value))} := by
  have hg:=WordHashCommonFieldGenerator.generated (layout dataWidth budget) .x (.register location) state.machine (by decide) base mask
  rw [writeRegister,WordHashCommonBackendMachine.sequence_state,through_snapshot]
  simp only [execute,WordHashCommonMetadataMachine.execute_erasure,snapshot]
  rw [hg.1,hg.2.1,hg.2.2.1,hg.2.2.2] <;> rfl

theorem write_register_count (dataWidth : Nat) (location : WordHashCallerIR.Location) (state : State dataWidth) :
    (execute (writeRegister dataWidth location) state).2≤5 := by
  have hg:=WordHashCommonFieldGenerator.generation_cost (layout dataWidth budget) .x (.register location) state.machine
  rw [writeRegister,WordHashCommonBackendMachine.sequence_count,through_count]
  change (WordHashCommonMetadataMachine.execute _ state.machine).2.length+2≤5
  omega

end DynamicLexBFS.WordHashCommonBackendActions
