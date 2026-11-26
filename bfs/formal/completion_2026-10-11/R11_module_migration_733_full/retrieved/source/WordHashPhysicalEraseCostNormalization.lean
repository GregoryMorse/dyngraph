module
public import WordHashPhysicalFrameCostNormalization

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalEraseCostNormalization
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashPhysicalStack (State)
open WordHashPhysicalFrameCostNormalization (factor factor_positive)

attribute [local irreducible] WordHashPhysicalEraseCallCost.unlinkProfile WordHashPhysicalEraseCallCost.plantProfile
  WordHashPhysicalEraseCallCost.closeProfile WordHashStackPhase.runProfile

theorem surround (head left right tail : Nat) (body : left≤factor*right) :
    head+left+tail≤factor*(head+right+tail) := by
  have hh : head≤factor*head := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right head factor_positive
  have ht : tail≤factor*tail := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right tail factor_positive
  rw [Nat.mul_add,Nat.mul_add]
  omega

theorem protected_charge (width : Nat) (again : Bool) (base : Nat) (limit : Word width) (frame : Frame width)
    (destination : Bool) (prior : WordHashHeapPut.State width) (heads lives : Word width)
    (scratch : Packet width) (key : Word width) (state : State width) :
    (WordHashPhysicalEraseCallCost.protectedProfile again base limit frame destination heads lives scratch key state).2≤
      factor*(WordHashPhysicalEraseCallCost.protectedProfile again base limit (WordHashFrameCounters.update frame destination prior)
        destination heads lives scratch key state).2 := by
  let pushed:=WordHashStackPhase.runProfile base (WordHashPhysicalErase.savedCode again) state
  let original:=WordHashPhysicalEraseCallCost.unlinkProfile base limit frame destination heads lives scratch key pushed.1
  let updated:=WordHashPhysicalEraseCallCost.unlinkProfile base limit (WordHashFrameCounters.update frame destination prior)
    destination heads lives scratch key pushed.1
  have same : updated.1=original.1 := by
    simp only [original,updated,WordHashPhysicalEraseCallCost.unlink_erasure,WordHashPhysicalFrameNormalization.unlink_frame_update]
  have child:=WordHashPhysicalFrameCostNormalization.unlink_charge width base limit frame destination prior heads lives scratch key pushed.1
  change original.2≤factor*updated.2 at child
  change pushed.2+original.2+(WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode original.1).2+8≤
    factor*(pushed.2+updated.2+(WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode updated.1).2+8)
  rw [same]
  simpa only [Nat.add_assoc] using surround pushed.2 original.2 updated.2
    ((WordHashStackPhase.runProfile base WordHashInteriorUnlinkCost.popCode original.1).2+8) child

attribute [local irreducible] WordHashPhysicalEraseCallCost.protectedProfile

theorem found_charge (width : Nat) (last : Bool) (base : Nat) (limit : Word width) (frame : Frame width)
    (destination : Bool) (prior : WordHashHeapPut.State width) (heads lives : Word width)
    (scratch : Packet width) (state : State width) :
    (WordHashPhysicalEraseCallCost.foundProfile last base limit frame destination heads lives scratch state).2≤
      factor*(WordHashPhysicalEraseCallCost.foundProfile last base limit (WordHashFrameCounters.update frame destination prior)
        destination heads lives scratch state).2 := by
  let oldFirst:=WordHashPhysicalEraseCallCost.protectedProfile false base limit frame destination heads lives scratch
    (state.store.registers (.argument .live)) state
  let newFirst:=WordHashPhysicalEraseCallCost.protectedProfile false base limit (WordHashFrameCounters.update frame destination prior)
    destination heads lives scratch (state.store.registers (.argument .live)) state
  have firstSame : newFirst.1=oldFirst.1 := by
    simp only [oldFirst,newFirst,WordHashPhysicalEraseCallCost.protected_erasure,WordHashPhysicalFrameNormalization.protected_frame_update]
  have firstCost:=protected_charge width false base limit frame destination prior heads lives scratch
    (state.store.registers (.argument .live)) state
  change oldFirst.2≤factor*newFirst.2 at firstCost
  cases last with
  | true =>
    have closed:=WordHashPhysicalFrameCostNormalization.close_charge width base limit frame destination prior
      (WordHashPhysicalErase.headCount oldFirst.1) (WordHashPhysicalErase.liveCount oldFirst.1) scratch oldFirst.1
    dsimp only [WordHashPhysicalEraseCallCost.foundProfile]
    simp only [ite_true]
    rw [firstSame]
    have total:=Nat.add_le_add firstCost closed
    rw [←Nat.mul_add] at total
    simpa only [Nat.zero_add] using surround 0 _ _ 2 total
  | false =>
    let oldSecond:=WordHashPhysicalEraseCallCost.protectedProfile true base limit frame destination
      (WordHashPhysicalErase.headCount oldFirst.1) (WordHashPhysicalErase.liveCount oldFirst.1) scratch oldFirst.1.saved.key oldFirst.1
    let newSecond:=WordHashPhysicalEraseCallCost.protectedProfile true base limit (WordHashFrameCounters.update frame destination prior) destination
      (WordHashPhysicalErase.headCount oldFirst.1) (WordHashPhysicalErase.liveCount oldFirst.1) scratch oldFirst.1.saved.key oldFirst.1
    have secondSame : newSecond.1=oldSecond.1 := by
      simp only [oldSecond,newSecond,WordHashPhysicalEraseCallCost.protected_erasure,WordHashPhysicalFrameNormalization.protected_frame_update]
    have secondCost:=protected_charge width true base limit frame destination prior
      (WordHashPhysicalErase.headCount oldFirst.1) (WordHashPhysicalErase.liveCount oldFirst.1) scratch oldFirst.1.saved.key oldFirst.1
    change oldSecond.2≤factor*newSecond.2 at secondCost
    let oldPlant:=WordHashPhysicalEraseCallCost.plantProfile base limit frame destination
      (WordHashPhysicalErase.headCount oldSecond.1) (WordHashPhysicalErase.liveCount oldSecond.1) scratch
      oldSecond.1.saved.address oldSecond.1.saved.key oldSecond.1.saved.value oldSecond.1
    let newPlant:=WordHashPhysicalEraseCallCost.plantProfile base limit (WordHashFrameCounters.update frame destination prior) destination
      (WordHashPhysicalErase.headCount oldSecond.1) (WordHashPhysicalErase.liveCount oldSecond.1) scratch
      oldSecond.1.saved.address oldSecond.1.saved.key oldSecond.1.saved.value oldSecond.1
    have plantSame : newPlant.1=oldPlant.1 := by
      simp only [oldPlant,newPlant,WordHashPhysicalEraseCallCost.plant_erasure,WordHashPhysicalFrameNormalization.plant_frame_update]
    have planted:=WordHashPhysicalFrameCostNormalization.plant_charge width base limit frame destination prior
      (WordHashPhysicalErase.headCount oldSecond.1) (WordHashPhysicalErase.liveCount oldSecond.1) scratch
      oldSecond.1.saved.address oldSecond.1.saved.key oldSecond.1.saved.value oldSecond.1
    change oldPlant.2≤factor*newPlant.2 at planted
    have closed:=WordHashPhysicalFrameCostNormalization.close_charge width base limit frame destination prior
      (WordHashPhysicalErase.headCount oldPlant.1) (WordHashPhysicalErase.liveCount oldPlant.1) scratch oldPlant.1
    dsimp only [WordHashPhysicalEraseCallCost.foundProfile]
    simp only [Bool.false_eq_true,ite_false]
    rw [firstSame,secondSame,plantSame]
    have total:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add firstCost secondCost) planted) closed
    rw [←Nat.mul_add,←Nat.mul_add,←Nat.mul_add] at total
    simpa only [Nat.zero_add] using surround 0 _ _ 7 total

attribute [local irreducible] WordHashPhysicalEraseCallCost.foundProfile

theorem inside_charge (width : Nat) (base : Nat) (limit : Word width) (frame : Frame width)
    (destination : Bool) (prior : WordHashHeapPut.State width) (scratch : Packet width) (state : State width) :
    (WordHashPhysicalEraseCost.insideProfile base limit frame destination scratch state).2≤
      factor*(WordHashPhysicalEraseCost.insideProfile base limit (WordHashFrameCounters.update frame destination prior)
        destination scratch state).2 := by
  have scaled (n : Nat) : n≤factor*n := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right n factor_positive
  dsimp only [WordHashPhysicalEraseCost.insideProfile]
  split
  · exact scaled _
  · split
    · exact scaled _
    · apply surround
      exact found_charge width _ base limit frame destination prior _ _ scratch _
end DynamicLexBFS.WordHashPhysicalEraseCostNormalization
