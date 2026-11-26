module
public import WordHashCommonBackendPayloadFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendPayload
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep)

def program (dataWidth : Nat) : Program dataWidth :=
  .sequence (WordHashCommonBackendActions.copy dataWidth .address .value)
    (WordHashCommonBackendActions.writeRegister dataWidth (.argument .live))

theorem program_count (dataWidth : Nat) (state : State dataWidth) : (execute (program dataWidth) state).2≤7 := by
  have hc:=WordHashCommonBackendActions.copy_count dataWidth .address .value state
  have hw:=WordHashCommonBackendActions.write_register_count dataWidth (.argument .live)
    (execute (WordHashCommonBackendActions.copy dataWidth .address .value) state).1
  rw [program,WordHashCommonBackendMachine.sequence_count]
  omega

theorem program_refines (dataWidth : Nat) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (value : Word dataWidth)
    (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state)
    (payload : state.extra .address=WordHashCommonRAM.data (layout dataWidth budget) value) :
    CoreRep dataWidth (execute (program dataWidth) state).1 (WordHashPhysicalCaller.write (.argument .live) value physical) ∧
    Cache dataWidth (execute (program dataWidth) state).1 ∧ (execute (program dataWidth) state).2≤7 := by
  obtain ⟨address,temporary,hr⟩:=h
  have same : address=value := WordHashCommonRAM.data_injective (layout dataWidth budget)
    ((hr.fields .address).symm.trans payload)
  subst address
  have hc:=WordHashCommonBackendAtomic.copy_refines dataWidth .address .value state ⟨physical,value,temporary⟩ hr cache
  have hw:=WordHashCommonBackendAtomic.write_register_refines dataWidth (.argument .live) _ _ hc.1 hc.2
  refine ⟨?_,?_,program_count dataWidth state⟩
  · rw [program,WordHashCommonBackendMachine.sequence_state]
    exact WordHashCommonBackendCore.full_core dataWidth _ _ hw.1
  · rw [program,WordHashCommonBackendMachine.sequence_state]
    exact hw.2

theorem program_ready (dataWidth : Nat) (state : WordHashCommonBackendBankState.Live dataWidth) :
    WordHashCommonBackendCore.Ready dataWidth (execute (program dataWidth) state.val.backend).1 := by
  obtain ⟨cache,physical,h⟩:=WordHashCommonBackendBankState.backend_ready state
  obtain ⟨address,temporary,hr⟩:=h
  have hp:=program_refines dataWidth state.val.backend physical address ⟨address,temporary,hr⟩ cache (hr.fields .address)
  exact ⟨hp.2.1,WordHashPhysicalCaller.write (.argument .live) address physical,hp.1⟩

def install (dataWidth : Nat) (state : WordHashCommonBackendBankState.Live dataWidth) : WordHashCommonBackendBankState.Live dataWidth × Nat :=
  WordHashCommonBackendBankState.lift dataWidth state (execute (program dataWidth) state.val.backend) (program_ready dataWidth state)

theorem install_refines (dataWidth : Nat) (state : WordHashCommonBackendBankState.Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (value : Word dataWidth)
    (h : CoreRep dataWidth state.val.backend physical)
    (payload : state.val.backend.extra .address=WordHashCommonRAM.data (layout dataWidth budget) value) :
    CoreRep dataWidth (install dataWidth state).1.val.backend (WordHashPhysicalCaller.write (.argument .live) value physical) ∧
    (install dataWidth state).2≤7 := by
  have hp:=program_refines dataWidth state.val.backend physical value h state.property.1 payload
  exact WordHashCommonBackendBankState.lift_correct_count dataWidth state _ _ _ hp.1 7 hp.2.2

end DynamicLexBFS.WordHashCommonBackendPayload
