module
public import WordHashCommonBackendPairGuard

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOperandPair
open WordHashCommonBackendMachine (State execute)
open WordHashCommonBackendRepresentation (Rep Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendPairGuard (meaning)
open WordHashInteriorUnlinkCost (Source)
open WordHashCommonROMLayout (layout budget)

def run (dataWidth : Nat) (left right : Source) (state : State dataWidth) : State dataWidth×Nat :=
  let prepared:=execute (WordHashCommonBackendPairGuard.prepare dataWidth left right) state
  let loaded:=execute (WordHashCommonBackendPairGuard.operands dataWidth) prepared.1
  (loaded.1,prepared.2+loaded.2)

theorem run_correct_cost (dataWidth : Nat) (left right : Source) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical)
    (cache : Cache dataWidth state) :
    Rep dataWidth (run dataWidth left right state).1 ⟨physical,meaning left physical,meaning right physical⟩ ∧
    Cache dataWidth (run dataWidth left right state).1 ∧
    (run dataWidth left right state).1.machine.core.registers .x=WordHashCommonRAM.data (layout dataWidth budget) (meaning left physical) ∧
    (run dataWidth left right state).1.machine.core.registers .y=WordHashCommonRAM.data (layout dataWidth budget) (meaning right physical) ∧
    (run dataWidth left right state).2≤14 := by
  let prepared:=(execute (WordHashCommonBackendPairGuard.prepare dataWidth left right) state).1
  have hp:=WordHashCommonBackendPairGuard.prepare_refines dataWidth left right state physical h cache
  have same:=WordHashCommonBackendPairGuard.operands_snapshot dataWidth prepared
  refine ⟨WordHashCommonBackendSnapshot.transport_rep hp.1 same,
    WordHashCommonBackendSnapshot.transport_cache hp.2 same,?_,?_,?_⟩
  · exact (WordHashCommonBackendPairGuard.operands_left dataWidth prepared).trans (hp.1.fields .address)
  · exact (WordHashCommonBackendPairGuard.operands_right dataWidth prepared).trans (hp.1.fields .value)
  · have bound:=WordHashCommonBackendPairGuard.prepare_count dataWidth left right state
    have count:=WordHashCommonBackendPairGuard.operands_count dataWidth prepared
    change (execute (WordHashCommonBackendPairGuard.prepare dataWidth left right) state).2+
      (execute (WordHashCommonBackendPairGuard.operands dataWidth) prepared).2≤14
    omega

end DynamicLexBFS.WordHashCommonBackendOperandPair
