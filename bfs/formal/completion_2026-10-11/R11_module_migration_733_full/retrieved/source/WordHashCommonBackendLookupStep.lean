module
public import WordHashCommonBackendCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendLookupStep
open WordHashLookupPacket (Word word)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep Ready fuel)

theorem kernel_store (dataWidth : Nat) (kernel : WordHashBankFootprint.Kernel) (store : WordHashFlatCaller.Store dataWidth) :
    (WordHashCommonSource.reference (WordHashCommonFamily.source (.kernel kernel)) store).1=
      WordHashInteriorStore.run (WordHashBankFootprint.code kernel) store := by
  change (WordHashSourcePreparation.ABI (WordHashInteriorLanguage.program (WordHashBankFootprint.code kernel)) store).1=_
  rw [WordHashSourcePreparation.ABI_erasure,WordHashCompiledDispatch.ABI_erasure] <;> rfl

theorem kernel_refines (dataWidth : Nat) (base : Word dataWidth) (kernel : WordHashBankFootprint.Kernel) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (.callback (.kernel kernel)) state).1 (WordHashPhysicalLoops.kernelRaw base.val kernel physical) ∧
    Cache dataWidth (execute (.callback (.kernel kernel)) state).1 ∧
    (execute (.callback (.kernel kernel)) state).2≤WordHashCommonROMNativeCall.allowance := by
  have hs:=WordHashCommonBackendCore.callback_refines dataWidth (.kernel kernel) state physical h cache
  rw [kernel_store] at hs
  rw [WordHashPhysicalLoops.kernelRaw,WordHashPhysicalStack.execute_eq_direct]
  change CoreRep dataWidth _ {physical with store:=WordHashInteriorStore.run (WordHashBankFootprint.code kernel) physical.store} ∧ _
  exact hs

def program (dataWidth : Nat) (base : Word dataWidth) : Program dataWidth :=
  .sequence (.callback (.kernel .packetStep)) (WordHashCommonBackendStackCode.instruction dataWidth base .decrementFuel True.intro)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) : State dataWidth × Nat :=
  execute (program dataWidth base) state

theorem profile_refines (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (profile dataWidth base state).1 (WordHashPhysicalLoops.stepRaw base.val physical) ∧
    Cache dataWidth (profile dataWidth base state).1 ∧
    (profile dataWidth base state).2≤WordHashCommonROMNativeCall.allowance+56 := by
  have hk:=kernel_refines dataWidth base .packetStep state physical h cache
  have hd:=WordHashCommonBackendCore.instruction_refines dataWidth base .decrementFuel True.intro _ _ hk.1 hk.2.1
  have hc:=WordHashCommonBackendStackCode.instruction_count dataWidth base .decrementFuel True.intro
    (execute (.callback (.kernel .packetStep)) state).1
  refine ⟨?_,?_,?_⟩
  · rw [profile,program,WordHashCommonBackendMachine.sequence_state]
    exact hd.1
  · rw [profile,program,WordHashCommonBackendMachine.sequence_state]
    exact hd.2
  · rw [profile,program,WordHashCommonBackendMachine.sequence_count]
    omega

theorem profile_ready (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) (h : Ready dataWidth state) :
    Ready dataWidth (profile dataWidth base state).1 := by
  obtain ⟨cache,physical,hr⟩:=h
  have hs:=profile_refines dataWidth base state physical hr cache
  exact WordHashCommonBackendCore.ready_of_core dataWidth _ _ hs.1 hs.2.1

theorem profile_fuel (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) (h : Ready dataWidth state) :
    fuel dataWidth (profile dataWidth base state).1=fuel dataWidth state-1 := by
  obtain ⟨cache,physical,hr⟩:=h
  have hs:=profile_refines dataWidth base state physical hr cache
  have before:=WordHashCommonBackendCore.fuel_matches dataWidth state physical hr
  have after:=WordHashCommonBackendCore.fuel_matches dataWidth (profile dataWidth base state).1 _ hs.1
  have hv : (word dataWidth ((WordHashInteriorLookup.fuel physical.store).val-1)).val=(WordHashInteriorLookup.fuel physical.store).val-1 :=
    WordHashLookupPacket.word_value _ _ (by have hf:=(WordHashInteriorLookup.fuel physical.store).isLt;omega)
  rw [WordHashPhysicalLoops.step_fuel,hv] at after
  exact after.trans (congrArg (fun n=>n-1) before.symm)

end DynamicLexBFS.WordHashCommonBackendLookupStep
