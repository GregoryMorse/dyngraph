module
public import WordHashCommonBackendStackLists

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendFramedCall
open WordHashLookupPacket (Word)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Rep Cache)

def program (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry) : Program dataWidth :=
  .sequence (WordHashCommonBackendStackLists.save dataWidth base)
    (.sequence (.callback entry) (WordHashCommonBackendStackLists.restore dataWidth base))

def reference {dataWidth : Nat} (base : Word dataWidth) (entry : WordHashCommonFamily.Entry)
    (state : WordHashStackPrimitive.Machine dataWidth) : WordHashStackPrimitive.Machine dataWidth :=
  let saved:=WordHashCommonBackendStackLists.reference base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
  let called:={saved with core:={saved.core with store:=(WordHashCommonSource.reference (WordHashCommonFamily.source entry) saved.core.store).1}}
  WordHashCommonBackendStackLists.reference base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) called

theorem reference_core (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry)
    (state : WordHashStackPrimitive.Machine dataWidth) :
    (reference base entry state).core=
      let saved:=WordHashPhysicalStack.run base.val (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state.core
      let called:={saved with store:=(WordHashCommonSource.reference (WordHashCommonFamily.source entry) saved.store).1}
      WordHashPhysicalStack.run base.val (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) called := by
  unfold reference
  rw [WordHashCommonBackendStackLists.reference_core dataWidth base _ (WordHashPhysicalStack.restore_only _),
    WordHashCommonBackendStackLists.reference_core dataWidth base _ (WordHashPhysicalStack.save_only _)]

theorem program_refines (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry)
    (state : State dataWidth) (expected : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth state expected) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (program dataWidth base entry) state).1 (reference base entry expected) ∧
    Cache dataWidth (execute (program dataWidth base entry) state).1 := by
  have saved:=WordHashCommonBackendStackLists.save_refines dataWidth base state expected h cache
  have called:=WordHashCommonBackendRepresentation.callback_refines dataWidth entry _ _ saved.1 saved.2
  have restored:=WordHashCommonBackendStackLists.restore_refines dataWidth base _ _ called.1 called.2.1
  rw [program,WordHashCommonBackendMachine.sequence_state,WordHashCommonBackendMachine.sequence_state]
  exact restored

theorem program_count (dataWidth : Nat) (base : Word dataWidth) (entry : WordHashCommonFamily.Entry)
    (state : State dataWidth) (expected : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth state expected) (cache : Cache dataWidth state) :
    (execute (program dataWidth base entry) state).2≤13272+WordHashCommonROMNativeCall.allowance := by
  have saved:=WordHashCommonBackendStackLists.save_refines dataWidth base state expected h cache
  have called:=WordHashCommonBackendRepresentation.callback_refines dataWidth entry _ _ saved.1 saved.2
  have hs:=WordHashCommonBackendStackLists.save_count dataWidth base state
  have hr:=WordHashCommonBackendStackLists.restore_count dataWidth base
    (execute (.callback entry) (execute (WordHashCommonBackendStackLists.save dataWidth base) state).1).1
  rw [program,WordHashCommonBackendMachine.sequence_count,WordHashCommonBackendMachine.sequence_count]
  omega

end DynamicLexBFS.WordHashCommonBackendFramedCall
