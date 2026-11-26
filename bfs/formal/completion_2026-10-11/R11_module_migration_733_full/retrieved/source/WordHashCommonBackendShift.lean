module
public import WordHashCommonBackendFuel

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendShift
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State execute put)
open WordHashCommonBackendRepresentation (Rep Cache)
open WordHashCommonBackendSnapshot (snapshot)
open WordHashCommonBackendWrites (referencePut)

-- Logical right shift is the word-RAM operation already used by InteriorHash.
-- It touches only one of the existing finite CPU registers.
def step (dataWidth : Nat) (destination left amount : WordHashCommonPrimitive.Register)
    (state : State dataWidth) : State dataWidth × Nat :=
  ({state with machine:={state.machine with core:=(WordHashCommonPrimitive.put state.machine.core destination
    (word (width (layout dataWidth budget))
      ((state.machine.core.registers left).val/(2^(state.machine.core.registers amount).val))))}},1)

theorem step_count (dataWidth : Nat) (destination left amount : WordHashCommonPrimitive.Register)
    (state : State dataWidth) : (step dataWidth destination left amount state).2=1 := rfl

theorem step_snapshot (dataWidth : Nat) (destination left amount : WordHashCommonPrimitive.Register)
    (state : State dataWidth) : snapshot (step dataWidth destination left amount state).1=snapshot state := rfl

theorem data_shift (cfg : Layout) (left amount : Word cfg.dataWidth) :
    word (width cfg) ((WordHashCommonRAM.data cfg left).val/(2^(WordHashCommonRAM.data cfg amount).val))=
      WordHashCommonRAM.data cfg (word cfg.dataWidth (left.val/(2^amount.val))) := by
  have hsmall : left.val/(2^amount.val)<2^cfg.dataWidth :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) left.isLt
  have hlarge:=Nat.lt_of_lt_of_le hsmall (WordHashCommonWord.power_mono (WordHashCommonLayout.data_width cfg))
  apply Fin.ext
  change (word (width cfg) (left.val/(2^amount.val))).val=(word cfg.dataWidth (left.val/(2^amount.val))).val
  rw [WordHashLookupPacket.word_value _ _ hlarge,WordHashLookupPacket.word_value _ _ hsmall]

def suffix (dataWidth : Nat) (state : State dataWidth) : State dataWidth × Nat :=
  let shifted:=step dataWidth .x .x .y state
  let captured:=execute (.capture .value .x) shifted.1
  (captured.1,shifted.2+captured.2)

theorem suffix_count (dataWidth : Nat) (state : State dataWidth) : (suffix dataWidth state).2=2 := rfl

theorem suffix_snapshot (dataWidth : Nat) (state : State dataWidth) :
    snapshot (suffix dataWidth state).1=snapshot (put state .value
      (word (width (layout dataWidth budget))
        ((state.machine.core.registers .x).val/(2^(state.machine.core.registers .y).val)))) := by
  rfl

theorem suffix_refines (dataWidth : Nat) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (left amount : Word dataWidth)
    (h : Rep dataWidth state reference) (cache : Cache dataWidth state)
    (hx : state.machine.core.registers .x=WordHashCommonRAM.data (layout dataWidth budget) left)
    (hy : state.machine.core.registers .y=WordHashCommonRAM.data (layout dataWidth budget) amount) :
    Rep dataWidth (suffix dataWidth state).1 (referencePut reference .value (word dataWidth (left.val/(2^amount.val)))) ∧
    Cache dataWidth (suffix dataWidth state).1 := by
  have hs:=suffix_snapshot dataWidth state
  rw [hx,hy] at hs
  have next:=hs.trans (congrArg (fun value : Word (width (layout dataWidth budget))=>snapshot (put state .value value))
    (data_shift (layout dataWidth budget) left amount))
  exact ⟨WordHashCommonBackendSnapshot.transport_rep (WordHashCommonBackendWrites.put_rep state reference h .value _) next,
    WordHashCommonBackendSnapshot.private_cache state _ cache .value _ next⟩

end DynamicLexBFS.WordHashCommonBackendShift
