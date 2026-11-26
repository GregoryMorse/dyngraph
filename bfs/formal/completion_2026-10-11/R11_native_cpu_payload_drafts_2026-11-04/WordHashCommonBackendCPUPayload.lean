module
public import WordHashCommonBackendCPUPutCore
public import WordHashCommonBackendPayload

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPayload
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend lift register)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)

attribute [local irreducible] WordHashCommonLayout.width
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def Payload (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (value : Word dataWidth) : Prop :=
  physical.core.memory (WordHashCommonBackendCPUStorage.address dataWidth (register (.extra .address)))=
    WordHashCommonRAM.data (layout dataWidth budget) value

def code (dataWidth : Nat) : WordHashCommonBackendCPUProgram.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUActionSetup.copyCode dataWidth .address .value)
    (WordHashCommonBackendCPUActionSetup.writeCode dataWidth (.argument .live))

def after (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  lift dataWidth logical (WordHashCommonBackendMachine.execute (WordHashCommonBackendPayload.program dataWidth) (backend dataWidth logical)).1

theorem payload_from_memory (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (value : Word dataWidth)
    (represented : Rep dataWidth physical.core.memory logical) (payload : Payload dataWidth physical value) :
    (backend dataWidth logical).extra .address=WordHashCommonRAM.data (layout dataWidth budget) value := by
  unfold Payload at payload
  rw [represented.bank,WordHashCommonBackendCPUFields.get_backend] at payload
  exact payload

theorem lowered (dataWidth : Nat) :
    WordHashCommonBackendCPUSetupLowering.Lowered dataWidth (WordHashCommonBackendPayload.program dataWidth) (code dataWidth) :=
  .sequence (WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .address .value)
    (WordHashCommonBackendCPUActionSetup.write_lowered dataWidth (.argument .live))

theorem safe (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashPhysicalStack.State dataWidth)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUProgram.Safe (code dataWidth) logical := by
  obtain ⟨address,temporary,full⟩:=original
  have copied:=WordHashCommonBackendAtomic.copy_refines dataWidth .address .value (backend dataWidth logical)
    ⟨reference,address,temporary⟩ full cache
  have effect:=(WordHashCommonBackendCPUSetupLowering.effects_charge dataWidth
    (WordHashCommonBackendCPUActionSetup.copy_lowered dataWidth .address .value) logical).1
  constructor
  · exact WordHashCommonBackendCPUActionSetup.copy_safe dataWidth .address .value logical
  · apply WordHashCommonBackendCPUActionSetup.write_safe
    rw [effect,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact copied.2

theorem profile_ready (dataWidth : Nat) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (value : Word dataWidth)
    (represented : Rep dataWidth physical.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical))
    (payload : (backend dataWidth logical).extra .address=WordHashCommonRAM.data (layout dataWidth budget) value) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendPayload.program dataWidth)) physical).1.core.memory
      (after dataWidth logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth logical))
      (WordHashPhysicalCaller.write (.argument .live) value reference) ∧
    Cache dataWidth (backend dataWidth (after dataWidth logical)) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendPayload.program dataWidth)) physical).2≤31 := by
  have actual:=WordHashCommonBackendCPUSetupLowering.correct_cost dataWidth (lowered dataWidth)
    physical logical represented (safe dataWidth logical reference original cache)
  have specification:=WordHashCommonBackendPayload.program_refines dataWidth (backend dataWidth logical) reference value original cache payload
  refine ⟨actual.1,?_,?_,?_⟩
  · rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact specification.1
  · rw [after,WordHashCommonBackendCPUSetupLowering.backend_lift]
    exact specification.2.1
  · obtain ⟨address,temporary,full⟩:=original
    have copied:=WordHashCommonBackendAtomic.copy_refines dataWidth .address .value (backend dataWidth logical)
      ⟨reference,address,temporary⟩ full cache
    have before:=WordHashCommonBackendCPUActionSetup.copy_correct_cost dataWidth .address .value physical logical represented
    have followingCache : Cache dataWidth (backend dataWidth (lift dataWidth logical
        (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.copy dataWidth .address .value) (backend dataWidth logical)).1)) := by
      rw [WordHashCommonBackendCPUSetupLowering.backend_lift]
      exact copied.2
    have written:=WordHashCommonBackendCPUActionSetup.write_correct_cost dataWidth (.argument .live)
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.copy dataWidth .address .value)) physical).1
      _ before.1 followingCache
    change (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.copy dataWidth .address .value)) physical).2+
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.writeRegister dataWidth (.argument .live)))
        (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.copy dataWidth .address .value)) physical).1).2≤31
    rw [before.2,written.2]
    exact Nat.le_refl 31

theorem ready_state (dataWidth : Nat) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth
      (WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendPayload.program dataWidth)) state.val) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  obtain ⟨address,temporary,full⟩:=core
  have actual:=profile_ready dataWidth state.val logical reference address bank ⟨address,temporary,full⟩ cache (full.fields .address)
  rw [WordHashCommonBackendCPUTargetRuntime.erasure] at actual
  exact ⟨after dataWidth logical,WordHashPhysicalCaller.write (.argument .live) address reference,actual.1,actual.2.1,actual.2.2.1⟩

def run (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth :=
  ⟨WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendPayload.program dataWidth)) state.val,
    ready_state dataWidth state⟩

def charge (dataWidth : Nat) (state : Live dataWidth) : Nat :=
  (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendPayload.program dataWidth)) state.val).2

theorem erasure (dataWidth : Nat) (state : Live dataWidth) :
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendPayload.program dataWidth)) state.val).1=
      (run dataWidth state).val := WordHashCommonBackendCPUTargetRuntime.erasure _ _

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashPhysicalStack.State dataWidth) (value : Word dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (payload : Payload dataWidth state.val value) :
    ∃ following, Rep dataWidth (run dataWidth state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalCaller.write (.argument .live) value reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ charge dataWidth state≤31 := by
  have actual:=profile_ready dataWidth state.val logical reference value represented original cache
    (payload_from_memory dataWidth state.val logical value represented payload)
  rw [erasure] at actual
  exact ⟨after dataWidth logical,actual⟩

theorem stored_reference (dataWidth : Nat) (state : Live dataWidth) (logical : WordHashCommonBackendOwnedCaller.State dataWidth)
    (reference : WordHashPhysicalStack.State dataWidth) (value : Word dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (payload : Payload dataWidth state.val value) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth state).val.core.memory
      (WordHashPhysicalCaller.write (.argument .live) value reference) := by
  obtain ⟨following,bank,core,_,_⟩:=correct_cost dataWidth state logical reference value represented original cache payload
  exact WordHashCommonBackendCPUStoredCore.transport dataWidth _ following bank _ core

end DynamicLexBFS.WordHashCommonBackendCPUPayload
