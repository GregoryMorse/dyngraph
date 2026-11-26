module
public import WordHashCommonBackendLookup

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendPairGuard
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Rep Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashInteriorUnlinkCost (Source)
open WordHashCommonBackendSnapshot (snapshot)

def meaning {dataWidth : Nat} (source : Source) (physical : WordHashPhysicalStack.State dataWidth) : Word dataWidth :=
  WordHashInteriorUnlinkCost.read source (WordHashPhysicalStack.snapshot physical)

def prepare (dataWidth : Nat) (left right : Source) : Program dataWidth :=
  .sequence (WordHashCommonBackendActions.source dataWidth left)
    (.sequence (WordHashCommonBackendActions.copy dataWidth .value .address)
      (WordHashCommonBackendActions.source dataWidth right))

theorem prepare_refines (dataWidth : Nat) (left right : Source) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    Rep dataWidth (execute (prepare dataWidth left right) state).1
      ⟨physical,meaning left physical,meaning right physical⟩ ∧
    Cache dataWidth (execute (prepare dataWidth left right) state).1 := by
  obtain ⟨address,value,hr⟩:=h
  have hl:=WordHashCommonBackendAtomic.source_refines dataWidth left state ⟨physical,address,value⟩ hr cache
  have hc:=WordHashCommonBackendAtomic.copy_refines dataWidth .value .address _ _ hl.1 hl.2
  have hx:=WordHashCommonBackendAtomic.source_refines dataWidth right _ _ hc.1 hc.2
  rw [prepare,WordHashCommonBackendMachine.sequence_state,WordHashCommonBackendMachine.sequence_state]
  exact hx

theorem prepare_count (dataWidth : Nat) (left right : Source) (state : State dataWidth) :
    (execute (prepare dataWidth left right) state).2≤12 := by
  have hl:=WordHashCommonBackendAtomic.source_count dataWidth left state
  have hr:=WordHashCommonBackendAtomic.source_count dataWidth right
    (execute (WordHashCommonBackendActions.copy dataWidth .value .address)
      (execute (WordHashCommonBackendActions.source dataWidth left) state).1).1
  rw [prepare,WordHashCommonBackendMachine.sequence_count,WordHashCommonBackendMachine.sequence_count,
    WordHashCommonBackendActions.copy_count]
  omega

def operands (dataWidth : Nat) : Program dataWidth := .sequence (.read .address .x) (.read .value .y)

theorem operands_snapshot (dataWidth : Nat) (state : State dataWidth) :
    snapshot (execute (operands dataWidth) state).1=snapshot state := rfl

theorem operands_left (dataWidth : Nat) (state : State dataWidth) :
    (execute (operands dataWidth) state).1.machine.core.registers .x=state.extra .address := rfl

theorem operands_right (dataWidth : Nat) (state : State dataWidth) :
    (execute (operands dataWidth) state).1.machine.core.registers .y=state.extra .value := rfl

theorem operands_count (dataWidth : Nat) (state : State dataWidth) :
    (execute (operands dataWidth) state).2=2 := rfl

def profile (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (state : State dataWidth) : (State dataWidth × Bool) × Nat :=
  let prepared:=execute (prepare dataWidth left right) state
  let loaded:=execute (operands dataWidth) prepared.1
  ((loaded.1,WordHashCommonPrimitive.compare comparison (loaded.1.machine.core.registers .x)
    (loaded.1.machine.core.registers .y)),prepared.2+loaded.2+1)

theorem profile_refines (dataWidth : Nat) (left right : Source) (comparison : WordHashCommonPrimitive.Comparison)
    (state : State dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (profile dataWidth left right comparison state).1.1 physical ∧
    Cache dataWidth (profile dataWidth left right comparison state).1.1 ∧
    (profile dataWidth left right comparison state).1.2=
      WordHashCommonBackendGuard.reference comparison (meaning left physical) (meaning right physical) ∧
    (profile dataWidth left right comparison state).2≤15 := by
  let prepared:=(execute (prepare dataWidth left right) state).1
  have hp:=prepare_refines dataWidth left right state physical h cache
  have hs:=operands_snapshot dataWidth prepared
  refine ⟨⟨meaning left physical,meaning right physical,WordHashCommonBackendSnapshot.transport_rep hp.1 hs⟩,
    WordHashCommonBackendSnapshot.transport_cache hp.2 hs,?_,?_⟩
  · change WordHashCommonPrimitive.compare comparison
      ((execute (operands dataWidth) prepared).1.machine.core.registers .x)
      ((execute (operands dataWidth) prepared).1.machine.core.registers .y)=_
    rw [operands_left,operands_right,hp.1.fields .address,hp.1.fields .value]
    exact WordHashCommonBackendGuard.compare_data (layout dataWidth budget) comparison _ _
  · have hc:=prepare_count dataWidth left right state
    have ht:=operands_count dataWidth prepared
    change (execute (prepare dataWidth left right) state).2+(execute (operands dataWidth) prepared).2+1≤15
    omega

end DynamicLexBFS.WordHashCommonBackendPairGuard
