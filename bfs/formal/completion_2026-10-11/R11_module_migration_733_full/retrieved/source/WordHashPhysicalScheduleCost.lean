module
public import WordHashPhysicalControlCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalScheduleCost
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)
open WordHashPhysicalControl (State Outcome Rep)
open WordHashPhysicalBank (Layout)

attribute [local irreducible] WordHashPhysicalControlCost.dualProfile WordHashPhysicalControlCost.eraseBothProfile
  WordHashInteriorControlCost.dualProfile WordHashInteriorControlCost.eraseBothProfile

def bodyFactor : Nat := WordHashPhysicalControlCost.dualFactor+WordHashPhysicalControlCost.batchFactor
def factor : Nat := bodyFactor+64

theorem factor_bounds : WordHashPhysicalControlCost.dualFactor≤bodyFactor ∧ WordHashPhysicalControlCost.batchFactor≤bodyFactor := by
  unfold bodyFactor;omega

def putProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (key value : Word width) (physical : State width) : Outcome width × Nat :=
  let edited:=WordHashPhysicalControlCost.dualProfile base limit frame scratch key value physical
  if edited.1.accepted then
    let migrated:=WordHashPhysicalControlCost.batchProfile base limit frame (word width 4) scratch edited.1.state
    (⟨migrated.1.state,true⟩,edited.2+migrated.2+48)
  else (⟨edited.1.state,false⟩,edited.2+32)

def eraseProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (key : Word width) (physical : State width) : Outcome width × Nat :=
  let edited:=WordHashPhysicalControlCost.eraseBothProfile base limit frame scratch key physical
  let migrated:=WordHashPhysicalControlCost.batchProfile base limit frame (word width 4) scratch edited.1.state
  (⟨migrated.1.state,true⟩,edited.2+migrated.2+48)

theorem put_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (key value : Word width) (physical : State width) :
    (putProfile base limit frame scratch key value physical).1=WordHashPhysicalSchedule.put base limit frame scratch key value physical := by
  simp only [putProfile,WordHashPhysicalSchedule.put,WordHashPhysicalControlCost.dual_erasure,WordHashPhysicalControlCost.batch_erasure]
  split <;> rfl

theorem erase_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (key : Word width) (physical : State width) :
    (eraseProfile base limit frame scratch key physical).1=WordHashPhysicalSchedule.erase base limit frame scratch key physical := by
  simp only [eraseProfile,WordHashPhysicalSchedule.erase,WordHashPhysicalControlCost.erase_both_erasure,WordHashPhysicalControlCost.batch_erasure]

theorem put_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key value : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(data.oldCount.val+1)≤capacity) :
    (putProfile base limit frame scratch key value physical).2≤factor*
      (WordHashInteriorControlCost.scheduledPutProfile limit frame data scratch key value stack).2 := by
  have ht:=WordHashPhysicalControl.dual_refines base capacity limit frame data scratch key value stack physical h oldGeo newGeo
    (WordHashPhysicalControl.word_budget base capacity stack.words data.oldCount oldGeo.fits hs)
  have qd:=Nat.le_trans (WordHashPhysicalControlCost.dual_reference_charge base capacity limit frame data scratch key value stack physical h oldGeo newGeo
    (WordHashPhysicalControl.word_budget base capacity stack.words data.oldCount oldGeo.fits hs)) (Nat.mul_le_mul_right _ factor_bounds.1)
  have hl:=WordHashPhysicalControl.dual_old_le base capacity limit frame data scratch key value stack oldGeo
  have hw:=WordHashInteriorControlCost.dual_words limit frame data scratch key value stack
  generalize he : WordHashInteriorControlCost.dualRaw limit frame data scratch key value stack=edited at ht hl hw
  generalize ha : WordHashPhysicalControl.dual base limit frame scratch key value physical=actual at ht
  have hs' : edited.1.words.length+8+4*(edited.2.state.oldCount.val+1)≤capacity := by rw [hw];omega
  have qb:=Nat.le_trans (WordHashPhysicalControlCost.batch_reference_charge base capacity limit frame (word width 4) edited.2.state scratch
    edited.1 actual.state ht.1 oldGeo newGeo hs') (Nat.mul_le_mul_right _ factor_bounds.2)
  unfold putProfile WordHashInteriorControlCost.scheduledPutProfile
  simp only [WordHashPhysicalControlCost.dual_erasure,←WordHashInteriorControlCost.dual_erasure]
  rw [he,ha,ht.2]
  split
  · unfold factor
    apply WordHashPhysicalEraseCallCost.absorb bodyFactor 64
      ((WordHashInteriorControlCost.dualProfile limit frame data scratch key value stack).2+
        (WordHashInteriorControlCost.batchProfile limit frame (word width 4) edited.2.state scratch edited.1).2)
    · rw [Nat.mul_add];omega
    · omega
  · unfold factor
    apply WordHashPhysicalEraseCallCost.absorb bodyFactor 64
      (WordHashInteriorControlCost.dualProfile limit frame data scratch key value stack).2
    · omega
    · omega

theorem erase_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hsOld : stack.words.length+8+4*(data.oldCount.val+1)≤capacity)
    (hsNew : stack.words.length+8+4*(data.newCount.val+1)≤capacity) :
    (eraseProfile base limit frame scratch key physical).2≤factor*
      (WordHashInteriorControlCost.scheduledEraseProfile limit frame data scratch key stack).2 := by
  have ht:=WordHashPhysicalControl.erase_both_refines base capacity limit frame data scratch key stack physical h oldGeo newGeo
    (WordHashPhysicalControl.word_budget base capacity stack.words data.oldCount oldGeo.fits hsOld)
    (WordHashPhysicalControl.word_budget base capacity stack.words data.newCount oldGeo.fits hsNew)
  have qe:=Nat.le_trans (WordHashPhysicalControlCost.erase_both_reference_charge base capacity limit frame data scratch key stack physical h oldGeo newGeo
    (WordHashPhysicalControl.word_budget base capacity stack.words data.oldCount oldGeo.fits hsOld)
    (WordHashPhysicalControl.word_budget base capacity stack.words data.newCount oldGeo.fits hsNew)) (Nat.mul_le_mul_right _ factor_bounds.1)
  have hl:=WordHashPhysicalSchedule.erase_both_old_le base capacity limit frame data scratch key stack oldGeo
  have hw:=WordHashInteriorControlCost.erase_both_words limit frame data scratch key stack
  generalize he : WordHashInteriorControlCost.eraseBothRaw limit frame data scratch key stack=edited at ht hl hw
  generalize ha : WordHashPhysicalControl.eraseBoth base limit frame scratch key physical=actual at ht
  have hs' : edited.1.words.length+8+4*(edited.2.state.oldCount.val+1)≤capacity := by rw [hw];omega
  have qb:=Nat.le_trans (WordHashPhysicalControlCost.batch_reference_charge base capacity limit frame (word width 4) edited.2.state scratch
    edited.1 actual.state ht.1 oldGeo newGeo hs') (Nat.mul_le_mul_right _ factor_bounds.2)
  unfold eraseProfile WordHashInteriorControlCost.scheduledEraseProfile
  simp only [WordHashPhysicalControlCost.erase_both_erasure,←WordHashInteriorControlCost.erase_both_erasure]
  rw [he,ha]
  unfold factor
  apply WordHashPhysicalEraseCallCost.absorb bodyFactor 64
    ((WordHashInteriorControlCost.eraseBothProfile limit frame data scratch key stack).2+
      (WordHashInteriorControlCost.batchProfile limit frame (word width 4) edited.2.state scratch edited.1).2)
  · rw [Nat.mul_add];omega
  · omega

theorem put_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key value : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(data.oldCount.val+1)≤capacity) :
    let expected:=(WordHashInteriorControlCost.scheduledPutProfile limit frame data scratch key value stack).1
    let actual:=(putProfile base limit frame scratch key value physical).1
    (Rep base capacity expected.1 expected.2.state actual.state ∧ actual.accepted=expected.2.accepted) ∧
      (putProfile base limit frame scratch key value physical).2≤factor*(WordHashInteriorControlCost.scheduledPutProfile limit frame data scratch key value stack).2 := by
  dsimp only
  constructor
  · rw [←WordHashInteriorControlCost.scheduled_put_erasure,put_erasure]
    exact WordHashPhysicalSchedule.put_refines base capacity limit frame data scratch key value stack physical h oldGeo newGeo hs
  · exact put_reference_charge base capacity limit frame data scratch key value stack physical h oldGeo newGeo hs

theorem erase_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hsOld : stack.words.length+8+4*(data.oldCount.val+1)≤capacity)
    (hsNew : stack.words.length+8+4*(data.newCount.val+1)≤capacity) :
    let expected:=(WordHashInteriorControlCost.scheduledEraseProfile limit frame data scratch key stack).1
    let actual:=(eraseProfile base limit frame scratch key physical).1
    (Rep base capacity expected.1 expected.2.state actual.state ∧ actual.accepted=expected.2.accepted) ∧
      (eraseProfile base limit frame scratch key physical).2≤factor*(WordHashInteriorControlCost.scheduledEraseProfile limit frame data scratch key stack).2 := by
  dsimp only
  constructor
  · rw [←WordHashInteriorControlCost.scheduled_erase_erasure,erase_erasure]
    exact WordHashPhysicalSchedule.erase_refines base capacity limit frame data scratch key stack physical h oldGeo newGeo hsOld hsNew
  · exact erase_reference_charge base capacity limit frame data scratch key stack physical h oldGeo newGeo hsOld hsNew

theorem put_word_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key value : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(data.oldCount.val+1)≤capacity) :
    (putProfile base limit frame scratch key value physical).2≤(factor*8192)*
      (WordHashABIControl.scheduledPut (WordHashABIErase.program width) limit frame data scratch key value).work := by
  have hp:=put_reference_charge base capacity limit frame data scratch key value stack physical h oldGeo newGeo hs
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame false oldGeo
  have ht:=Nat.mul_le_mul_left factor (WordHashInteriorControlCost.scheduled_put_work limit frame data scratch key value stack oldGeo.literals hw.2.2)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

theorem erase_word_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hsOld : stack.words.length+8+4*(data.oldCount.val+1)≤capacity)
    (hsNew : stack.words.length+8+4*(data.newCount.val+1)≤capacity) :
    (eraseProfile base limit frame scratch key physical).2≤(factor*8192)*
      (WordHashABIControl.scheduledErase (WordHashABIErase.program width) limit frame data scratch key).work := by
  have hp:=erase_reference_charge base capacity limit frame data scratch key stack physical h oldGeo newGeo hsOld hsNew
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame false oldGeo
  have ht:=Nat.mul_le_mul_left factor (WordHashInteriorControlCost.scheduled_erase_work limit frame data scratch key stack oldGeo.literals hw.2.2)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

end DynamicLexBFS.WordHashPhysicalScheduleCost
