module
public import WordHashCommonBackendBankLiveFront

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendBankFixed
open WordHashLookupPacket (Word word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendBankState (Live)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendIngress (InputRep)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance

theorem kernel_refines (dataWidth : Nat) (base : Word dataWidth) (kernel : WordHashBankFootprint.Kernel) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical) :
    CoreRep dataWidth (WordHashCommonBackendBankState.call dataWidth (.kernel kernel) state).1.val.backend
      (WordHashPhysicalLoops.kernelRaw base.val kernel physical) ∧
    (WordHashCommonBackendBankState.call dataWidth (.kernel kernel) state).2≤WordHashCommonROMNativeCall.allowance := by
  have hp:=WordHashCommonBackendBankState.call_refines dataWidth (.kernel kernel) state physical h
  rw [WordHashCommonBackendLookupStep.kernel_store] at hp
  rw [WordHashPhysicalLoops.kernelRaw,WordHashPhysicalStack.execute_eq_direct]
  change CoreRep dataWidth _ {physical with store:=WordHashInteriorStore.run (WordHashBankFootprint.code kernel) physical.store} ∧ _
  exact hp

def finish (dataWidth : Nat) (kernel : WordHashBankFootprint.Kernel) (prepared : Live dataWidth × Nat) : Live dataWidth × Nat :=
  let changed:=WordHashCommonBackendBankState.call dataWidth (.kernel kernel) prepared.1
  let returned:=WordHashCommonBackendBankState.call dataWidth (.caller .bankReturn) changed.1
  (returned.1,prepared.2+changed.2+returned.2)

theorem finish_refines (dataWidth : Nat) (base : Word dataWidth) (kernel : WordHashBankFootprint.Kernel)
    (prepared : Live dataWidth × Nat) (physical : WordHashPhysicalStack.State dataWidth)
    (h : CoreRep dataWidth prepared.1.val.backend physical) (chargeBound : Nat) (hc : prepared.2≤chargeBound) :
    CoreRep dataWidth (finish dataWidth kernel prepared).1.val.backend
      (WordHashPhysicalBank.returned (WordHashPhysicalLoops.kernelRaw base.val kernel physical)) ∧
    (finish dataWidth kernel prepared).2≤chargeBound+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance := by
  have hk:=kernel_refines dataWidth base kernel prepared.1 physical h
  have hr:=WordHashCommonBackendBankState.caller_refines dataWidth .bankReturn _ _ hk.1
  exact ⟨hr.1,Nat.add_le_add (Nat.add_le_add hc hk.2) hr.2⟩

def plant (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) : Live dataWidth × Nat :=
  finish dataWidth .plant (WordHashCommonBackendBankLiveFront.hashed dataWidth destination .fuel state)

theorem plant_refines (dataWidth : Nat) (base : Word dataWidth) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (location key value : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical)
    (hi : InputRep state.val (WordHashMaterializedSetup.source limit frame physical.store.heap scratch key value location)) :
    CoreRep dataWidth (plant dataWidth destination state).1.val.backend
      (WordHashPhysicalBank.plant base.val limit frame destination scratch location key value physical) ∧
    (plant dataWidth destination state).2≤((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57)+
      WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance := by
  have hp:=WordHashCommonBackendBankLiveFront.hashed_refines dataWidth limit frame destination scratch key value location .fuel state physical h hi
  exact finish_refines dataWidth base .plant _ _ hp.1 _ hp.2

def close (dataWidth : Nat) (destination : Bool) (state : Live dataWidth) : Live dataWidth × Nat :=
  finish dataWidth .close (WordHashCommonBackendBankLiveFront.front dataWidth destination false state)

theorem close_refines (dataWidth : Nat) (base : Word dataWidth) (limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state.val.backend physical)
    (hi : InputRep state.val (WordHashMaterializedSetup.source limit frame physical.store.heap scratch
      (WordHashControlFrames.live frame destination) (word dataWidth 0) (word dataWidth 0))) :
    CoreRep dataWidth (close dataWidth destination state).1.val.backend
      (WordHashPhysicalBank.close base.val limit frame destination scratch physical) ∧
    (close dataWidth destination state).2≤(474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+
      WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance := by
  have hp:=WordHashCommonBackendBankLiveFront.front_refines dataWidth destination false state _ physical h hi
  exact finish_refines dataWidth base .close _ _ hp.1 _ hp.2

end DynamicLexBFS.WordHashCommonBackendBankFixed
