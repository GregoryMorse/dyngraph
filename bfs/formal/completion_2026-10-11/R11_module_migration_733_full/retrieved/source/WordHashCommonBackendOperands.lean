module
public import WordHashCommonBackendShift

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOperands
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Rep Cache)
open WordHashCommonBackendSnapshot (snapshot Snapshot)

def tail (dataWidth : Nat) (right : WordHashCallerIR.Location) : Program dataWidth :=
  .sequence (.core (WordHashCommonBackendActions.registerLoad dataWidth right)) (.read .value .x)

theorem tail_facts (dataWidth : Nat) (right : WordHashCallerIR.Location) (state : State dataWidth)
    (cache : Cache dataWidth state) :
    snapshot (execute (tail dataWidth right) state).1=snapshot state ∧
    (execute (tail dataWidth right) state).1.machine.core.registers .x=state.extra .value ∧
    (execute (tail dataWidth right) state).1.machine.core.registers .y=
      state.machine.core.memory (WordHashCommonLayout.registerAddress (layout dataWidth budget) right) := by
  have hg:=WordHashCommonBackendActions.register_load_facts dataWidth right state.machine cache.1 cache.2.1
  refine ⟨?_,?_,?_⟩
  · change Snapshot.mk
      (WordHashCommonMetadataMachine.execute (WordHashCommonBackendActions.registerLoad dataWidth right) state.machine).1.core.memory
      state.extra
      (WordHashCommonMetadataMachine.execute (WordHashCommonBackendActions.registerLoad dataWidth right) state.machine).1.base
      (WordHashCommonMetadataMachine.execute (WordHashCommonBackendActions.registerLoad dataWidth right) state.machine).1.mask=snapshot state
    rw [hg.1,hg.2.2.1,hg.2.2.2];rfl
  · rfl
  · exact hg.2.1

theorem tail_count (dataWidth : Nat) (right : WordHashCallerIR.Location) (state : State dataWidth) :
    (execute (tail dataWidth right) state).2≤5 := by
  have hg:=WordHashCommonBackendActions.register_load_count dataWidth right state.machine
  rw [tail,WordHashCommonBackendMachine.sequence_count]
  change (WordHashCommonMetadataMachine.execute _ _).2.length+1≤5
  omega

def program (dataWidth : Nat) (left : WordHashInteriorUnlinkCost.Source) (right : WordHashCallerIR.Location) : Program dataWidth :=
  .sequence (WordHashCommonBackendActions.source dataWidth left) (tail dataWidth right)

theorem program_refines (dataWidth : Nat) (left : WordHashInteriorUnlinkCost.Source) (right : WordHashCallerIR.Location)
    (state : State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth state reference) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (program dataWidth left right) state).1 (WordHashStackPrimitive.atom (.source left) reference) ∧
    Cache dataWidth (execute (program dataWidth left right) state).1 ∧
    (execute (program dataWidth left right) state).1.machine.core.registers .x=
      WordHashCommonRAM.data (layout dataWidth budget)
        (WordHashInteriorUnlinkCost.read left (WordHashPhysicalStack.snapshot reference.core)) ∧
    (execute (program dataWidth left right) state).1.machine.core.registers .y=
      WordHashCommonRAM.data (layout dataWidth budget) (reference.core.store.registers right) := by
  have hs:=WordHashCommonBackendAtomic.source_refines dataWidth left state reference h cache
  have ht:=tail_facts dataWidth right _ hs.2
  rw [program,WordHashCommonBackendMachine.sequence_state]
  exact ⟨WordHashCommonBackendSnapshot.transport_rep hs.1 ht.1,
    WordHashCommonBackendSnapshot.transport_cache hs.2 ht.1,
    ht.2.1.trans (hs.1.fields .value),
    ht.2.2.trans (WordHashCommonBackendRepresentation.store_register hs.1.memory right)⟩

theorem program_count (dataWidth : Nat) (left : WordHashInteriorUnlinkCost.Source) (right : WordHashCallerIR.Location)
    (state : State dataWidth) : (execute (program dataWidth left right) state).2≤10 := by
  have hs:=WordHashCommonBackendAtomic.source_count dataWidth left state
  have ht:=tail_count dataWidth right (execute (WordHashCommonBackendActions.source dataWidth left) state).1
  rw [program,WordHashCommonBackendMachine.sequence_count]
  exact Nat.add_le_add hs ht

end DynamicLexBFS.WordHashCommonBackendOperands
