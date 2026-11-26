import WordHashCommonBackendBankFixed
import WordHashPhysicalBankCost
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendFixedTransfer
open WordHashLookupPacket (Word word Packet)
open WordHashCommonBackendBankState (Live)
open WordHashCommonBackendCore (CoreRep)
open WordHashCommonBackendIngress (InputRep)
open WordHashInteriorUnlinkCost (StackState)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance

def plantFactor : Nat := ((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57)+
  WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance
def closeFactor : Nat := (474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+
  WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance
def refreshFactor : Nat := 474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance

theorem plant_logical_charge (dataWidth : Nat) (base limit : Word dataWidth)
    (frame : WordHashFlatControl.Frame dataWidth) (destination : Bool)
    (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth) (location key value : Word dataWidth)
    (logical : StackState dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (state : Live dataWidth) (hn : CoreRep dataWidth state.val.backend physical)
    (hi : InputRep state.val (WordHashMaterializedSetup.source limit frame physical.store.heap scratch key value location)) :
    (WordHashCommonBackendBankFixed.plant dataWidth destination state).2≤plantFactor*
      (WordHashInteriorBankCost.plantProfile limit frame destination heap scratch location key value logical).2 := by
  have hp:=WordHashCommonBackendBankFixed.plant_refines dataWidth base limit frame destination scratch location key value state physical hn hi
  have hm:=Nat.mul_le_mul_left plantFactor
    (WordHashPhysicalBankCost.plant_reference_positive limit frame destination heap scratch location key value logical)
  rw [Nat.mul_one] at hm
  exact Nat.le_trans hp.2 hm

theorem close_logical_charge (dataWidth : Nat) (base limit : Word dataWidth)
    (frame : WordHashFlatControl.Frame dataWidth) (destination : Bool)
    (heap : Word dataWidth→Word dataWidth) (scratch : Packet dataWidth)
    (logical : StackState dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (state : Live dataWidth) (hn : CoreRep dataWidth state.val.backend physical)
    (hi : InputRep state.val (WordHashMaterializedSetup.source limit frame physical.store.heap scratch
      (WordHashControlFrames.live frame destination) (word dataWidth 0) (word dataWidth 0))) :
    (WordHashCommonBackendBankFixed.close dataWidth destination state).2≤closeFactor*
      (WordHashInteriorBankCost.closeProfile limit frame destination heap scratch logical).2 := by
  have hp:=WordHashCommonBackendBankFixed.close_refines dataWidth base limit frame destination scratch state physical hn hi
  have hm:=Nat.mul_le_mul_left closeFactor
    (WordHashPhysicalBankCost.close_reference_positive limit frame destination heap scratch logical)
  rw [Nat.mul_one] at hm
  exact Nat.le_trans hp.2 hm

theorem refresh_logical_charge (dataWidth : Nat) (frame : WordHashFlatControl.Frame dataWidth) (destination : Bool)
    (bank : WordHashHeapPut.State dataWidth) (scratch : Packet dataWidth)
    (logical : StackState dataWidth) (physical : WordHashPhysicalStack.State dataWidth)
    (state : Live dataWidth) (hn : CoreRep dataWidth state.val.backend physical)
    (hi : InputRep state.val (WordHashInteriorPorts.source frame bank scratch)) :
    (WordHashCommonBackendBankLiveFront.front dataWidth destination true state).2≤refreshFactor*
      (WordHashInteriorBankCost.refreshProfile frame destination bank scratch logical).2 := by
  have hp:=WordHashCommonBackendBankLiveFront.front_refines dataWidth destination true state _ physical hn hi
  have hm:=Nat.mul_le_mul_left refreshFactor
    (WordHashPhysicalBankCost.refresh_reference_positive frame destination bank scratch logical)
  rw [Nat.mul_one] at hm
  exact Nat.le_trans hp.2 hm

end DynamicLexBFS.WordHashCommonBackendFixedTransfer
