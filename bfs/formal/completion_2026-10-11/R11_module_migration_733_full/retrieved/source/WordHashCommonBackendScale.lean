module
public import WordHashCommonBackendCaller

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendScale
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State Program execute put)
open WordHashCommonBackendRepresentation (Rep Cache field)
open WordHashCommonBackendSnapshot (snapshot)
open WordHashCommonBackendWrites (referencePut)

theorem multiply_data (cfg : Layout) (left right : Word cfg.dataWidth) :
    WordHashCommonCode.bitAnd
      (WordHashCommonPrimitive.calculate .multiply (WordHashCommonRAM.data cfg left) (WordHashCommonRAM.data cfg right))
      (word (width cfg) (2^cfg.dataWidth-1))=
      WordHashCommonRAM.data cfg (word cfg.dataWidth (left.val*right.val)) := by
  rw [WordHashCommonCode.bitAnd_mask cfg]
  exact WordHashCommonWord.multiply_preserves (WordHashCommonLayout.data_width cfg) left right

def suffix (dataWidth : Nat) : Program dataWidth :=
  .sequence (WordHashCommonBackendActions.atom dataWidth (.binary .multiply .x .y .x))
    (.sequence (.core (.readMask .z))
      (.sequence (WordHashCommonBackendActions.atom dataWidth (.binary .bitAnd .x .x .z)) (.capture .value .x)))

theorem suffix_snapshot (dataWidth : Nat) (state : State dataWidth) :
    snapshot (execute (suffix dataWidth) state).1=snapshot (put state .value
      (WordHashCommonCode.bitAnd
        (WordHashCommonPrimitive.calculate .multiply (state.machine.core.registers .y) (state.machine.core.registers .x))
        state.machine.mask)) := by
  simp [suffix,WordHashCommonBackendActions.atom,execute,WordHashCommonMetadataMachine.execute,
    WordHashCommonMetadataMachine.run,WordHashCommonPrimitive.execute,WordHashCommonPrimitive.atom,
    WordHashCommonPrimitive.put,WordHashCommonPrimitive.calculate,snapshot,put]

theorem suffix_count (dataWidth : Nat) (state : State dataWidth) : (execute (suffix dataWidth) state).2=4 := rfl

theorem suffix_refines (dataWidth literal : Nat) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (h : Rep dataWidth state reference) (cache : Cache dataWidth state)
    (hx : state.machine.core.registers .x=WordHashCommonRAM.data (layout dataWidth budget) reference.value)
    (hy : state.machine.core.registers .y=WordHashCommonRAM.data (layout dataWidth budget) (word dataWidth literal)) :
    Rep dataWidth (execute (suffix dataWidth) state).1
      (referencePut reference .value (word dataWidth ((word dataWidth literal).val*reference.value.val))) ∧
    Cache dataWidth (execute (suffix dataWidth) state).1 := by
  have hs:=suffix_snapshot dataWidth state
  rw [hx,hy,cache.2.1] at hs
  have next:=hs.trans (congrArg (fun value : Word (width (layout dataWidth budget))=>snapshot (put state .value value))
    (multiply_data (layout dataWidth budget) (word dataWidth literal) reference.value))
  exact ⟨WordHashCommonBackendSnapshot.transport_rep (WordHashCommonBackendWrites.put_rep state reference h .value _) next,
    WordHashCommonBackendSnapshot.private_cache state _ cache .value _ next⟩

def program (dataWidth literal : Nat) : Program dataWidth :=
  .sequence (WordHashCommonBackendGuard.tail dataWidth literal) (suffix dataWidth)

theorem program_refines (dataWidth literal : Nat) (state : State dataWidth)
    (reference : WordHashStackPrimitive.Machine dataWidth) (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (program dataWidth literal) state).1
      (referencePut reference .value (word dataWidth ((word dataWidth literal).val*reference.value.val))) ∧
    Cache dataWidth (execute (program dataWidth literal) state).1 := by
  have ht:=WordHashCommonBackendGuard.tail_facts dataWidth literal state cache
  have hp:=WordHashCommonBackendSnapshot.transport_rep h ht.1
  have hc:=WordHashCommonBackendSnapshot.transport_cache cache ht.1
  rw [program,WordHashCommonBackendMachine.sequence_state]
  exact suffix_refines dataWidth literal _ reference hp hc (ht.2.1.trans (h.fields .value)) ht.2.2

theorem program_count (dataWidth literal : Nat) (state : State dataWidth) :
    (execute (program dataWidth literal) state).2≤8 := by
  have ht:=WordHashCommonBackendGuard.tail_count dataWidth literal state
  rw [program,WordHashCommonBackendMachine.sequence_count,suffix_count]
  omega

end DynamicLexBFS.WordHashCommonBackendScale
