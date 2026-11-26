module
public import WordHashCommonBackendShift

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendLeftShift
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State execute put)
open WordHashCommonBackendRepresentation (Rep Cache)
open WordHashCommonBackendSnapshot (snapshot)
open WordHashCommonBackendWrites (referencePut)

-- The logical left-shift word-RAM operation, followed by data-width masking.
-- As with the existing right shift, this is an explicit common-word CPU step.
def step (dataWidth : Nat) (destination left amount : WordHashCommonPrimitive.Register)
    (state : State dataWidth) : State dataWidth×Nat :=
  ({state with machine:={state.machine with core:=(WordHashCommonPrimitive.put state.machine.core destination
    (word (width (layout dataWidth budget))
      ((state.machine.core.registers left).val*2^(state.machine.core.registers amount).val)))}},1)

theorem data_shift (cfg : Layout) (left amount : Word cfg.dataWidth) :
    WordHashCommonCode.bitAnd
      (word (width cfg) ((WordHashCommonRAM.data cfg left).val*2^(WordHashCommonRAM.data cfg amount).val))
      (word (width cfg) (2^cfg.dataWidth-1))=
      WordHashCommonRAM.data cfg (word cfg.dataWidth (left.val*2^amount.val)) := by
  rw [WordHashCommonCode.bitAnd_mask cfg]
  exact WordHashCommonWord.mask_word (WordHashCommonLayout.data_width cfg) _

def tail (dataWidth : Nat) : WordHashCommonBackendMachine.Program dataWidth :=
  .sequence (.core (.readMask .z))
    (.sequence (WordHashCommonBackendActions.atom dataWidth (.binary .bitAnd .x .x .z)) (.capture .value .x))

def suffix (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let shifted:=step dataWidth .x .x .y state
  let masked:=execute (tail dataWidth) shifted.1
  (masked.1,shifted.2+masked.2)

theorem suffix_count (dataWidth : Nat) (state : State dataWidth) : (suffix dataWidth state).2=4 := rfl

theorem suffix_snapshot (dataWidth : Nat) (state : State dataWidth) :
    snapshot (suffix dataWidth state).1=snapshot (put state .value
      (WordHashCommonCode.bitAnd
        (word (width (layout dataWidth budget))
          ((state.machine.core.registers .x).val*2^(state.machine.core.registers .y).val)) state.machine.mask)) := by
  simp [suffix,step,tail,WordHashCommonBackendActions.atom,execute,WordHashCommonMetadataMachine.execute,
    WordHashCommonMetadataMachine.run,WordHashCommonPrimitive.execute,WordHashCommonPrimitive.atom,
    WordHashCommonPrimitive.put,snapshot,put] <;> rfl

theorem suffix_refines (dataWidth : Nat) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (left amount : Word dataWidth)
    (h : Rep dataWidth state reference) (cache : Cache dataWidth state)
    (hx : state.machine.core.registers .x=WordHashCommonRAM.data (layout dataWidth budget) left)
    (hy : state.machine.core.registers .y=WordHashCommonRAM.data (layout dataWidth budget) amount) :
    Rep dataWidth (suffix dataWidth state).1
      (referencePut reference .value (word dataWidth (left.val*2^amount.val))) ∧
    Cache dataWidth (suffix dataWidth state).1 := by
  have hs:=suffix_snapshot dataWidth state
  rw [hx,hy,cache.2.1] at hs
  have next:=hs.trans (congrArg (fun value : Word (width (layout dataWidth budget))=>snapshot (put state .value value))
    (data_shift (layout dataWidth budget) left amount))
  exact ⟨WordHashCommonBackendSnapshot.transport_rep (WordHashCommonBackendWrites.put_rep state reference h .value _) next,
    WordHashCommonBackendSnapshot.private_cache state _ cache .value _ next⟩

end DynamicLexBFS.WordHashCommonBackendLeftShift
