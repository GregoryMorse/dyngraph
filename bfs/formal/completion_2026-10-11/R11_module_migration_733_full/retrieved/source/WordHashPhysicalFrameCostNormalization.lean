module
public import WordHashPhysicalCostRegisterErasure
public import WordHashPhysicalFrameNormalization
public import WordHashPhysicalEraseCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalFrameCostNormalization
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashPhysicalStack (State)
open WordHashPhysicalRegisterErasure (withRegisters)

attribute [local irreducible] WordHashPhysicalBankCost.refreshProfile WordHashPhysicalBankCost.unlinkProfile
  WordHashPhysicalBankCost.plantProfile WordHashPhysicalBankCost.closeProfile WordHashPhysicalBankCost.frontAllowance

def factor : Nat := 1+(WordHashPhysicalBankCost.frontAllowance+4)

theorem factor_positive : 1≤factor := by unfold factor;omega

theorem prefix_charge (head other body : Nat) (bound : head≤WordHashPhysicalBankCost.frontAllowance) :
    head+body+4≤factor*(other+body+4) := by
  have positive : 1≤other+body+4 := by omega
  have fixedPart : WordHashPhysicalBankCost.frontAllowance+4≤
      (WordHashPhysicalBankCost.frontAllowance+4)*(other+body+4) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (WordHashPhysicalBankCost.frontAllowance+4) positive
  unfold factor
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem unlink_charge (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width)
    (destination : Bool) (prior : WordHashHeapPut.State width) (heads lives : Word width)
    (scratch : Packet width) (key : Word width) (state : State width) :
    (WordHashPhysicalEraseCallCost.unlinkProfile base limit frame destination heads lives scratch key state).2≤
      factor*(WordHashPhysicalEraseCallCost.unlinkProfile base limit (WordHashFrameCounters.update frame destination prior)
        destination heads lives scratch key state).2 := by
  let original:=WordHashPhysicalBankCost.refreshProfile frame destination heads lives scratch state
  let updated:=WordHashPhysicalBankCost.refreshProfile (WordHashFrameCounters.update frame destination prior)
    destination heads lives scratch state
  have frames : (WordHashFlatABI.view updated.1.store).frame=(WordHashFlatABI.view original.1.store).frame := by
    dsimp only [original,updated]
    rw [WordHashPhysicalBankCost.refresh_erasure,WordHashPhysicalBankCost.refresh_erasure]
    exact WordHashPhysicalFrameNormalization.refreshed_frame_update width frame destination prior heads lives scratch state
  have registers : updated.1=withRegisters updated.1.store.registers original.1 := by
    dsimp only [original,updated]
    rw [WordHashPhysicalBankCost.refresh_erasure,WordHashPhysicalBankCost.refresh_erasure]
    exact WordHashPhysicalFrameNormalization.refresh_comparison width (WordHashFrameCounters.update frame destination prior)
      frame destination heads lives scratch state
  have child : WordHashPhysicalBankCost.unlinkProfile base limit (WordHashFlatABI.view updated.1.store).frame destination scratch key updated.1=
      WordHashPhysicalBankCost.unlinkProfile base limit (WordHashFlatABI.view original.1.store).frame destination scratch key original.1 := by
    rw [frames,registers,WordHashPhysicalCostRegisterErasure.unlink]
  have bound:=WordHashPhysicalBankCost.refresh_work frame destination heads lives scratch state
  change original.2≤WordHashPhysicalBankCost.frontAllowance at bound
  change original.2+(WordHashPhysicalBankCost.unlinkProfile base limit (WordHashFlatABI.view original.1.store).frame destination scratch key original.1).2+4≤
    factor*(updated.2+(WordHashPhysicalBankCost.unlinkProfile base limit (WordHashFlatABI.view updated.1.store).frame destination scratch key updated.1).2+4)
  rw [child]
  exact prefix_charge original.2 updated.2 _ bound

theorem plant_charge (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width)
    (destination : Bool) (prior : WordHashHeapPut.State width) (heads lives : Word width)
    (scratch : Packet width) (location key value : Word width) (state : State width) :
    (WordHashPhysicalEraseCallCost.plantProfile base limit frame destination heads lives scratch location key value state).2≤
      factor*(WordHashPhysicalEraseCallCost.plantProfile base limit (WordHashFrameCounters.update frame destination prior)
        destination heads lives scratch location key value state).2 := by
  let original:=WordHashPhysicalBankCost.refreshProfile frame destination heads lives scratch state
  let updated:=WordHashPhysicalBankCost.refreshProfile (WordHashFrameCounters.update frame destination prior)
    destination heads lives scratch state
  have frames : (WordHashFlatABI.view updated.1.store).frame=(WordHashFlatABI.view original.1.store).frame := by
    dsimp only [original,updated]
    rw [WordHashPhysicalBankCost.refresh_erasure,WordHashPhysicalBankCost.refresh_erasure]
    exact WordHashPhysicalFrameNormalization.refreshed_frame_update width frame destination prior heads lives scratch state
  have registers : updated.1=withRegisters updated.1.store.registers original.1 := by
    dsimp only [original,updated]
    rw [WordHashPhysicalBankCost.refresh_erasure,WordHashPhysicalBankCost.refresh_erasure]
    exact WordHashPhysicalFrameNormalization.refresh_comparison width (WordHashFrameCounters.update frame destination prior)
      frame destination heads lives scratch state
  have child : WordHashPhysicalBankCost.plantProfile base limit (WordHashFlatABI.view updated.1.store).frame destination scratch location key value updated.1=
      WordHashPhysicalBankCost.plantProfile base limit (WordHashFlatABI.view original.1.store).frame destination scratch location key value original.1 := by
    rw [frames,registers,WordHashPhysicalCostRegisterErasure.plant]
  have bound:=WordHashPhysicalBankCost.refresh_work frame destination heads lives scratch state
  change original.2≤WordHashPhysicalBankCost.frontAllowance at bound
  change original.2+(WordHashPhysicalBankCost.plantProfile base limit (WordHashFlatABI.view original.1.store).frame destination scratch location key value original.1).2+4≤
    factor*(updated.2+(WordHashPhysicalBankCost.plantProfile base limit (WordHashFlatABI.view updated.1.store).frame destination scratch location key value updated.1).2+4)
  rw [child]
  exact prefix_charge original.2 updated.2 _ bound

theorem close_charge (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width)
    (destination : Bool) (prior : WordHashHeapPut.State width) (heads lives : Word width)
    (scratch : Packet width) (state : State width) :
    (WordHashPhysicalEraseCallCost.closeProfile base limit frame destination heads lives scratch state).2≤
      factor*(WordHashPhysicalEraseCallCost.closeProfile base limit (WordHashFrameCounters.update frame destination prior)
        destination heads lives scratch state).2 := by
  let original:=WordHashPhysicalBankCost.refreshProfile frame destination heads lives scratch state
  let updated:=WordHashPhysicalBankCost.refreshProfile (WordHashFrameCounters.update frame destination prior)
    destination heads lives scratch state
  have frames : (WordHashFlatABI.view updated.1.store).frame=(WordHashFlatABI.view original.1.store).frame := by
    dsimp only [original,updated]
    rw [WordHashPhysicalBankCost.refresh_erasure,WordHashPhysicalBankCost.refresh_erasure]
    exact WordHashPhysicalFrameNormalization.refreshed_frame_update width frame destination prior heads lives scratch state
  have registers : updated.1=withRegisters updated.1.store.registers original.1 := by
    dsimp only [original,updated]
    rw [WordHashPhysicalBankCost.refresh_erasure,WordHashPhysicalBankCost.refresh_erasure]
    exact WordHashPhysicalFrameNormalization.refresh_comparison width (WordHashFrameCounters.update frame destination prior)
      frame destination heads lives scratch state
  have child : WordHashPhysicalBankCost.closeProfile base limit (WordHashFlatABI.view updated.1.store).frame destination scratch updated.1=
      WordHashPhysicalBankCost.closeProfile base limit (WordHashFlatABI.view original.1.store).frame destination scratch original.1 := by
    rw [frames,registers,WordHashPhysicalCostRegisterErasure.close]
  have bound:=WordHashPhysicalBankCost.refresh_work frame destination heads lives scratch state
  change original.2≤WordHashPhysicalBankCost.frontAllowance at bound
  change original.2+(WordHashPhysicalBankCost.closeProfile base limit (WordHashFlatABI.view original.1.store).frame destination scratch original.1).2+4≤
    factor*(updated.2+(WordHashPhysicalBankCost.closeProfile base limit (WordHashFlatABI.view updated.1.store).frame destination scratch updated.1).2+4)
  rw [child]
  exact prefix_charge original.2 updated.2 _ bound
end DynamicLexBFS.WordHashPhysicalFrameCostNormalization
