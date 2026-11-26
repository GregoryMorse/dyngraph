module
public import WordHashPhysicalControl

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalSchedule
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)
open WordHashPhysicalControl (State Outcome Rep)
open WordHashPhysicalBank (Layout)

theorem erase_both_old_le {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key : Word width) (stack : StackState width)
    (geo : Layout base capacity limit frame false) :
    (WordHashInteriorControlCost.eraseBothRaw limit frame data scratch key stack).2.state.oldCount.val≤data.oldCount.val := by
  unfold WordHashInteriorControlCost.eraseBothRaw
  dsimp only
  exact WordHashPhysicalControl.erase_live_le base capacity limit frame false (WordHashHeapMigration.oldState data) scratch key stack geo

def put {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (key value : Word width) (physical : State width) : Outcome width :=
  let edited:=WordHashPhysicalControl.dual base limit frame scratch key value physical
  if edited.accepted then
    let migrated:=WordHashPhysicalControl.batch base limit frame (word width 4) scratch edited.state
    ⟨migrated.state,true⟩
  else ⟨edited.state,false⟩

theorem put_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key value : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(data.oldCount.val+1)≤capacity) :
    let expected:=WordHashInteriorControlCost.scheduledPutRaw limit frame data scratch key value stack
    let actual:=put base limit frame scratch key value physical
    Rep base capacity expected.1 expected.2.state actual.state ∧ actual.accepted=expected.2.accepted := by
  have ht:=WordHashPhysicalControl.dual_refines base capacity limit frame data scratch key value stack physical h oldGeo newGeo
    (WordHashPhysicalControl.word_budget base capacity stack.words data.oldCount oldGeo.fits hs)
  have hl:=WordHashPhysicalControl.dual_old_le base capacity limit frame data scratch key value stack oldGeo
  have hw:=WordHashInteriorControlCost.dual_words limit frame data scratch key value stack
  generalize he : WordHashInteriorControlCost.dualRaw limit frame data scratch key value stack=edited at ht hl hw
  generalize ha : WordHashPhysicalControl.dual base limit frame scratch key value physical=actual at ht
  have hs' : edited.1.words.length+8+4*(edited.2.state.oldCount.val+1)≤capacity := by rw [hw];omega
  have hb:=WordHashPhysicalControl.batch_refines base capacity limit frame (word width 4) edited.2.state scratch edited.1 actual.state ht.1 oldGeo newGeo hs'
  unfold put WordHashInteriorControlCost.scheduledPutRaw
  dsimp only
  rw [he,ha,ht.2]
  split
  · exact ⟨hb.1,rfl⟩
  · exact ⟨ht.1,rfl⟩

def erase {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (key : Word width) (physical : State width) : Outcome width :=
  let edited:=WordHashPhysicalControl.eraseBoth base limit frame scratch key physical
  let migrated:=WordHashPhysicalControl.batch base limit frame (word width 4) scratch edited.state
  ⟨migrated.state,true⟩

theorem erase_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hsOld : stack.words.length+8+4*(data.oldCount.val+1)≤capacity)
    (hsNew : stack.words.length+8+4*(data.newCount.val+1)≤capacity) :
    let expected:=WordHashInteriorControlCost.scheduledEraseRaw limit frame data scratch key stack
    let actual:=erase base limit frame scratch key physical
    Rep base capacity expected.1 expected.2.state actual.state ∧ actual.accepted=expected.2.accepted := by
  have ht:=WordHashPhysicalControl.erase_both_refines base capacity limit frame data scratch key stack physical h oldGeo newGeo
    (WordHashPhysicalControl.word_budget base capacity stack.words data.oldCount oldGeo.fits hsOld)
    (WordHashPhysicalControl.word_budget base capacity stack.words data.newCount oldGeo.fits hsNew)
  have hl:=erase_both_old_le base capacity limit frame data scratch key stack oldGeo
  have hw:=WordHashInteriorControlCost.erase_both_words limit frame data scratch key stack
  generalize he : WordHashInteriorControlCost.eraseBothRaw limit frame data scratch key stack=edited at ht hl hw
  generalize ha : WordHashPhysicalControl.eraseBoth base limit frame scratch key physical=actual at ht
  have hs' : edited.1.words.length+8+4*(edited.2.state.oldCount.val+1)≤capacity := by rw [hw];omega
  have hb:=WordHashPhysicalControl.batch_refines base capacity limit frame (word width 4) edited.2.state scratch edited.1 actual.state ht.1 oldGeo newGeo hs'
  unfold erase WordHashInteriorControlCost.scheduledEraseRaw
  dsimp only
  rw [he,ha]
  exact ⟨hb.1,rfl⟩

theorem put_returns_sp {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key value : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(data.oldCount.val+1)≤capacity) :
    (put base limit frame scratch key value physical).state.core.sp=physical.core.sp := by
  have ht:=(put_refines base capacity limit frame data scratch key value stack physical h oldGeo newGeo hs).1
  apply Fin.ext
  rw [ht.stack.height,WordHashInteriorControlCost.scheduled_put_words,h.stack.height]

theorem erase_returns_sp {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hsOld : stack.words.length+8+4*(data.oldCount.val+1)≤capacity)
    (hsNew : stack.words.length+8+4*(data.newCount.val+1)≤capacity) :
    (erase base limit frame scratch key physical).state.core.sp=physical.core.sp := by
  have ht:=(erase_refines base capacity limit frame data scratch key stack physical h oldGeo newGeo hsOld hsNew).1
  apply Fin.ext
  rw [ht.stack.height,WordHashInteriorControlCost.scheduled_erase_words,h.stack.height]

end DynamicLexBFS.WordHashPhysicalSchedule
