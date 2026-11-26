module
public import WordHashCommonBackendOperands

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBinary
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State Program execute put)
open WordHashCommonBackendRepresentation (Rep Cache)
open WordHashCommonBackendSnapshot (snapshot)
open WordHashCommonBackendWrites (referencePut)

def calculate {dataWidth : Nat} (subtract : Bool) (left right : Word dataWidth) : Word dataWidth :=
  word dataWidth (if subtract then left.val-right.val else left.val*right.val)

theorem data_calculate (cfg : Layout) (subtract : Bool) (left right : Word cfg.dataWidth) :
    WordHashCommonCode.bitAnd
      (WordHashCommonPrimitive.calculate (if subtract then .subtract else .multiply)
        (WordHashCommonRAM.data cfg left) (WordHashCommonRAM.data cfg right))
      (word (width cfg) (2^cfg.dataWidth-1))=WordHashCommonRAM.data cfg (calculate subtract left right) := by
  rw [WordHashCommonCode.bitAnd_mask cfg]
  cases subtract with
  | false => exact WordHashCommonWord.multiply_preserves (WordHashCommonLayout.data_width cfg) left right
  | true => exact WordHashCommonWord.subtract_preserves (WordHashCommonLayout.data_width cfg) left right

def suffix (dataWidth : Nat) (subtract : Bool) : Program dataWidth :=
  .sequence (WordHashCommonBackendActions.atom dataWidth (.binary (if subtract then .subtract else .multiply) .x .x .y))
    (.sequence (.core (.readMask .z))
      (.sequence (WordHashCommonBackendActions.atom dataWidth (.binary .bitAnd .x .x .z)) (.capture .value .x)))

theorem suffix_snapshot (dataWidth : Nat) (subtract : Bool) (state : State dataWidth) :
    snapshot (execute (suffix dataWidth subtract) state).1=snapshot (put state .value
      (WordHashCommonCode.bitAnd
        (WordHashCommonPrimitive.calculate (if subtract then .subtract else .multiply)
          (state.machine.core.registers .x) (state.machine.core.registers .y)) state.machine.mask)) := by
  simp [suffix,WordHashCommonBackendActions.atom,execute,WordHashCommonMetadataMachine.execute,
    WordHashCommonMetadataMachine.run,WordHashCommonPrimitive.execute,WordHashCommonPrimitive.atom,
    WordHashCommonPrimitive.put,snapshot,put] <;> rfl

theorem suffix_count (dataWidth : Nat) (subtract : Bool) (state : State dataWidth) :
    (execute (suffix dataWidth subtract) state).2≤5 := by
  cases subtract <;> simp [suffix,WordHashCommonBackendActions.atom,execute,
    WordHashCommonMetadataMachine.execute,WordHashCommonPrimitive.execute,
    WordHashCommonPrimitive.events_length,WordHashCommonPrimitive.atomBound]

theorem suffix_refines (dataWidth : Nat) (subtract : Bool) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (left right : Word dataWidth)
    (h : Rep dataWidth state reference) (cache : Cache dataWidth state)
    (hx : state.machine.core.registers .x=WordHashCommonRAM.data (layout dataWidth budget) left)
    (hy : state.machine.core.registers .y=WordHashCommonRAM.data (layout dataWidth budget) right) :
    Rep dataWidth (execute (suffix dataWidth subtract) state).1 (referencePut reference .value (calculate subtract left right)) ∧
    Cache dataWidth (execute (suffix dataWidth subtract) state).1 := by
  have hs:=suffix_snapshot dataWidth subtract state
  rw [hx,hy,cache.2.1] at hs
  have next:=hs.trans (congrArg (fun value : Word (width (layout dataWidth budget))=>snapshot (put state .value value))
    (data_calculate (layout dataWidth budget) subtract left right))
  exact ⟨WordHashCommonBackendSnapshot.transport_rep (WordHashCommonBackendWrites.put_rep state reference h .value _) next,
    WordHashCommonBackendSnapshot.private_cache state _ cache .value _ next⟩

def program (dataWidth : Nat) (subtract : Bool) (left : WordHashInteriorUnlinkCost.Source)
    (right destination : WordHashCallerIR.Location) : Program dataWidth :=
  .sequence (WordHashCommonBackendOperands.program dataWidth left right)
    (.sequence (suffix dataWidth subtract) (WordHashCommonBackendActions.writeRegister dataWidth destination))

def result {dataWidth : Nat} (subtract : Bool) (left : WordHashInteriorUnlinkCost.Source)
    (right destination : WordHashCallerIR.Location) (reference : WordHashStackPrimitive.Machine dataWidth) :
    WordHashStackPrimitive.Machine dataWidth :=
  WordHashStackPrimitive.atom (.register destination) (referencePut reference .value
    (calculate subtract (WordHashInteriorUnlinkCost.read left (WordHashPhysicalStack.snapshot reference.core))
      (reference.core.store.registers right)))

theorem program_refines (dataWidth : Nat) (subtract : Bool) (left : WordHashInteriorUnlinkCost.Source)
    (right destination : WordHashCallerIR.Location) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (program dataWidth subtract left right destination) state).1
      (result subtract left right destination reference) ∧
    Cache dataWidth (execute (program dataWidth subtract left right destination) state).1 := by
  have ho:=WordHashCommonBackendOperands.program_refines dataWidth left right state reference h cache
  have hs:=suffix_refines dataWidth subtract _ _ _ _ ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
  have hw:=WordHashCommonBackendAtomic.write_register_refines dataWidth destination _ _ hs.1 hs.2
  rw [program,WordHashCommonBackendMachine.sequence_state,WordHashCommonBackendMachine.sequence_state]
  exact hw

theorem program_count (dataWidth : Nat) (subtract : Bool) (left : WordHashInteriorUnlinkCost.Source)
    (right destination : WordHashCallerIR.Location) (state : State dataWidth) :
    (execute (program dataWidth subtract left right destination) state).2≤20 := by
  have ho:=WordHashCommonBackendOperands.program_count dataWidth left right state
  have hs:=suffix_count dataWidth subtract (execute (WordHashCommonBackendOperands.program dataWidth left right) state).1
  have hw:=WordHashCommonBackendActions.write_register_count dataWidth destination
    (execute (suffix dataWidth subtract) (execute (WordHashCommonBackendOperands.program dataWidth left right) state).1).1
  rw [program,WordHashCommonBackendMachine.sequence_count,WordHashCommonBackendMachine.sequence_count]
  omega

end DynamicLexBFS.WordHashCommonBackendBinary
