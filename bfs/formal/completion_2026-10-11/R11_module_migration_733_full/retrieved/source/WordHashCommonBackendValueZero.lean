module
public import WordHashCommonBackendGuard

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendValueZero
open WordHashLookupPacket (Word word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State execute)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep)

def profile (dataWidth : Nat) (state : State dataWidth) : (State dataWidth×Bool)×Nat :=
  let checked:=execute (WordHashCommonBackendGuard.tail dataWidth 0) state
  ((checked.1,WordHashCommonPrimitive.compare .equal
    (checked.1.machine.core.registers .x) (checked.1.machine.core.registers .y)),checked.2+1)

theorem profile_correct_cost (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical)
    (cache : Cache dataWidth state) (value : Word dataWidth)
    (loaded : state.extra .value=WordHashCommonRAM.data (layout dataWidth budget) value) :
    CoreRep dataWidth (profile dataWidth state).1.1 physical ∧
    Cache dataWidth (profile dataWidth state).1.1 ∧
    (profile dataWidth state).1.2=decide (value.val=0) ∧ (profile dataWidth state).2≤5 := by
  obtain ⟨address,oldValue,hr⟩:=h
  have ht:=WordHashCommonBackendGuard.tail_facts dataWidth 0 state cache
  refine ⟨⟨address,oldValue,WordHashCommonBackendSnapshot.transport_rep hr ht.1⟩,
    WordHashCommonBackendSnapshot.transport_cache cache ht.1,?_,?_⟩
  · have hx:=ht.2.1.trans loaded
    change WordHashCommonPrimitive.compare .equal
      ((execute (WordHashCommonBackendGuard.tail dataWidth 0) state).1.machine.core.registers .x)
      ((execute (WordHashCommonBackendGuard.tail dataWidth 0) state).1.machine.core.registers .y)=_
    rw [hx,ht.2.2]
    exact WordHashCommonBackendGuard.compare_data (layout dataWidth budget) .equal value (word dataWidth 0)
  · have hc:=WordHashCommonBackendGuard.tail_count dataWidth 0 state
    change (execute (WordHashCommonBackendGuard.tail dataWidth 0) state).2+1≤5
    omega

end DynamicLexBFS.WordHashCommonBackendValueZero
