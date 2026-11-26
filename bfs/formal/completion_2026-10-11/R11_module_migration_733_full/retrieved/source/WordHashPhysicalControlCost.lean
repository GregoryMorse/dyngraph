module
public import WordHashPhysicalControlFrontCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalControlCost
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)
open WordHashPhysicalControl (State Outcome Rep)
open WordHashPhysicalBank (Layout)

attribute [local irreducible] WordHashPhysicalControlFrontCost.factor
  WordHashPhysicalControlFrontCost.putProfile WordHashPhysicalControlFrontCost.eraseProfile
  WordHashPhysicalControlFrontCost.loadProfile WordHashInteriorControlCost.putProfile
  WordHashInteriorControlCost.eraseProfile WordHashInteriorControlCost.loadProfile

def dualFactor : Nat := WordHashPhysicalControlFrontCost.factor+128
def transferBody : Nat := WordHashPhysicalControlFrontCost.factor+dualFactor
def transferOverhead : Nat := 128+WordHashWordProgram.testWork WordHashWordTransfer.missing
def transferFactor : Nat := transferBody+transferOverhead
def batchFactor : Nat := transferFactor+64

def dualProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (key value : Word width) (physical : State width) : Outcome width × Nat :=
  let placed:=WordHashPhysicalControlFrontCost.putProfile base limit frame true physical.newHead physical.newCount scratch key value physical.core
  if (WordHashPhysicalControl.returnedPacket placed.1).answerTag.val=0 then
    (⟨{physical with core:=placed.1},false⟩,placed.2+64)
  else
    let removed:=WordHashPhysicalControlFrontCost.eraseProfile base limit frame false physical.oldHead physical.oldCount scratch key placed.1
    (⟨⟨removed.1.state,removed.1.heads,removed.1.lives,WordHashPhysicalErase.headCount placed.1,WordHashPhysicalErase.liveCount placed.1⟩,true⟩,
      placed.2+removed.2+96)

def eraseBothProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (key : Word width) (physical : State width) : Outcome width × Nat :=
  let first:=WordHashPhysicalControlFrontCost.eraseProfile base limit frame false physical.oldHead physical.oldCount scratch key physical.core
  let second:=WordHashPhysicalControlFrontCost.eraseProfile base limit frame true physical.newHead physical.newCount scratch key first.1.state
  (⟨⟨second.1.state,first.1.heads,first.1.lives,second.1.heads,second.1.lives⟩,true⟩,first.2+second.2+96)

theorem dual_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (key value : Word width) (physical : State width) :
    (dualProfile base limit frame scratch key value physical).1=WordHashPhysicalControl.dual base limit frame scratch key value physical := by
  simp only [dualProfile,WordHashPhysicalControl.dual,WordHashPhysicalControlFrontCost.put_erasure,WordHashPhysicalControlFrontCost.erase_erasure]
  split <;> rfl

theorem erase_both_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (key : Word width) (physical : State width) :
    (eraseBothProfile base limit frame scratch key physical).1=WordHashPhysicalControl.eraseBoth base limit frame scratch key physical := by
  simp only [eraseBothProfile,WordHashPhysicalControl.eraseBoth,WordHashPhysicalControlFrontCost.erase_erasure]

attribute [local irreducible] dualProfile eraseBothProfile

theorem dual_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key value : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(word width (data.oldCount.val+1)).val≤capacity) :
    (dualProfile base limit frame scratch key value physical).2≤dualFactor*
      (WordHashInteriorControlCost.dualProfile limit frame data scratch key value stack).2 := by
  let placed:=WordHashInteriorControlCost.putRaw limit frame true (WordHashHeapMigration.newState data) scratch key value stack
  let actual:=WordHashPhysicalControl.put base limit frame true physical.newHead physical.newCount scratch key value physical.core
  have hp : WordHashPhysicalStack.Rep base capacity placed actual := by
    dsimp only [actual];rw [h.newHead,h.newCount]
    exact WordHashPhysicalControl.put_refines base capacity limit frame true _ scratch key value stack physical.core h.stack
      (WordHashPhysicalControl.incoming_heap base capacity stack data physical h) newGeo
  have qp : (WordHashPhysicalControlFrontCost.putProfile base limit frame true physical.newHead physical.newCount scratch key value physical.core).2≤
      WordHashPhysicalControlFrontCost.factor*(WordHashInteriorControlCost.putProfile limit frame true (WordHashHeapMigration.newState data) scratch key value stack).2 := by
    rw [h.newHead,h.newCount]
    exact WordHashPhysicalControlFrontCost.put_reference_charge base capacity limit frame true (WordHashHeapMigration.newState data) scratch key value stack physical.core h.stack
      (WordHashPhysicalControl.incoming_heap base capacity stack data physical h) newGeo
  have packet:=WordHashPhysicalControl.returned_packet base capacity placed actual hp
  let both:=WordHashHeapMigration.installNew data (WordHashWordInsert.result (WordHashInteriorControlCost.observation placed).1)
  have qe:=WordHashPhysicalControlFrontCost.erase_reference_charge base capacity limit frame false (WordHashHeapMigration.oldState both)
    scratch key placed actual hp (by intro a _;rfl) oldGeo
    (by simpa only [both,WordHashHeapMigration.oldState,WordHashHeapMigration.installNew,placed,WordHashInteriorControlCost.put_words] using hs)
  change (WordHashPhysicalControlFrontCost.eraseProfile base limit frame false data.oldHead data.oldCount scratch key actual).2≤_ at qe
  dsimp only [actual] at qe
  unfold dualProfile WordHashInteriorControlCost.dualProfile WordHashInteriorControl.value
  simp only [WordHashPhysicalControlFrontCost.put_erasure,←WordHashInteriorControlCost.put_erasure]
  rw [packet]
  dsimp only [placed]
  by_cases hz : (WordHashInteriorControlCost.observation placed).1.packet.answerTag.val=0
  · dsimp only [placed] at hz
    simp only [hz,ite_true]
    unfold dualFactor
    apply WordHashPhysicalEraseCallCost.absorb WordHashPhysicalControlFrontCost.factor 128
      (WordHashInteriorControlCost.putProfile limit frame true (WordHashHeapMigration.newState data) scratch key value stack).2
    · omega
    · omega
  · dsimp only [placed] at hz
    simp only [hz,ite_false]
    rw [h.oldHead,h.oldCount]
    unfold dualFactor
    apply WordHashPhysicalEraseCallCost.absorb WordHashPhysicalControlFrontCost.factor 128
      ((WordHashInteriorControlCost.putProfile limit frame true (WordHashHeapMigration.newState data) scratch key value stack).2+
        (WordHashInteriorControlCost.eraseProfile limit frame false (WordHashHeapMigration.oldState both) scratch key placed).2)
    · rw [Nat.mul_add];omega
    · dsimp only [both,placed];omega

theorem erase_both_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hsOld : stack.words.length+8+4*(word width (data.oldCount.val+1)).val≤capacity)
    (hsNew : stack.words.length+8+4*(word width (data.newCount.val+1)).val≤capacity) :
    (eraseBothProfile base limit frame scratch key physical).2≤dualFactor*
      (WordHashInteriorControlCost.eraseBothProfile limit frame data scratch key stack).2 := by
  let first:=WordHashInteriorControlCost.eraseRaw limit frame false (WordHashHeapMigration.oldState data) scratch key stack
  let actual:=WordHashPhysicalControl.erase base limit frame false data.oldHead data.oldCount scratch key physical.core
  have h1:=WordHashPhysicalControl.erase_refines base capacity limit frame false (WordHashHeapMigration.oldState data) scratch key stack physical.core h.stack
    (WordHashPhysicalControl.incoming_heap base capacity stack data physical h) oldGeo hsOld
  have q1:=WordHashPhysicalControlFrontCost.erase_reference_charge base capacity limit frame false (WordHashHeapMigration.oldState data) scratch key stack physical.core h.stack
    (WordHashPhysicalControl.incoming_heap base capacity stack data physical h) oldGeo hsOld
  change (WordHashPhysicalControlFrontCost.eraseProfile base limit frame false data.oldHead data.oldCount scratch key physical.core).2≤_ at q1
  have hm : ∀ a,WordHashPhysicalStack.outside base capacity a → first.1.store.heap a=first.2.memory a := by
    intro a ha;exact (h1.1.heap a ha).symm.trans (h1.2.2.2 a ha)
  have q2:=WordHashPhysicalControlFrontCost.erase_reference_charge base capacity limit frame true
    (WordHashHeapMigration.newState (WordHashHeapMigration.installOld data first.2)) scratch key first.1 actual.state h1.1 hm newGeo
    (by simpa only [WordHashHeapMigration.newState,WordHashHeapMigration.installOld,first,WordHashInteriorControlCost.erase_words] using hsNew)
  change (WordHashPhysicalControlFrontCost.eraseProfile base limit frame true data.newHead data.newCount scratch key actual.state).2≤_ at q2
  dsimp only [actual] at q2
  unfold eraseBothProfile WordHashInteriorControlCost.eraseBothProfile
  simp only [WordHashPhysicalControlFrontCost.erase_erasure,←WordHashInteriorControlCost.erase_erasure]
  rw [h.oldHead,h.oldCount,h.newHead,h.newCount]
  change _≤dualFactor*(30+(WordHashInteriorControlCost.eraseProfile limit frame false (WordHashHeapMigration.oldState data) scratch key stack).2+4+30+
    (WordHashInteriorControlCost.eraseProfile limit frame true (WordHashHeapMigration.newState (WordHashHeapMigration.installOld data first.2)) scratch key first.1).2+4+8)
  unfold dualFactor
  apply WordHashPhysicalEraseCallCost.absorb WordHashPhysicalControlFrontCost.factor 128
    ((WordHashInteriorControlCost.eraseProfile limit frame false (WordHashHeapMigration.oldState data) scratch key stack).2+
      (WordHashInteriorControlCost.eraseProfile limit frame true (WordHashHeapMigration.newState (WordHashHeapMigration.installOld data first.2)) scratch key first.1).2)
  · rw [Nat.mul_add];omega
  · omega

def transferProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (physical : State width) : Outcome width × Nat :=
  let loaded:=WordHashPhysicalControlFrontCost.loadProfile base limit frame scratch physical
  let common:=loaded.2+WordHashWordProgram.testWork WordHashWordTransfer.missing+32
  if WordHashInteriorStore.test WordHashWordTransfer.missing loaded.1.store then
    (⟨{physical with core:=loaded.1},false⟩,common)
  else
    let changed:=dualProfile base limit frame scratch (WordHashInteriorStore.machine loaded.1.store).packet.key
      (WordHashInteriorStore.machine loaded.1.store).packet.value {physical with core:=loaded.1}
    (changed.1,common+changed.2+64)

theorem transfer_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (physical : State width) :
    (transferProfile base limit frame scratch physical).1=WordHashPhysicalControl.transfer base limit frame scratch physical := by
  simp only [transferProfile,WordHashPhysicalControl.transfer,WordHashPhysicalControlFrontCost.load_erasure,dual_erasure]
  split <;> rfl

attribute [local irreducible] transferProfile

theorem transfer_factor_bounds : WordHashPhysicalControlFrontCost.factor≤transferBody ∧ dualFactor≤transferBody := by
  unfold transferBody;omega

theorem transfer_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(word width (data.oldCount.val+1)).val≤capacity) :
    (transferProfile base limit frame scratch physical).2≤transferFactor*
      (WordHashInteriorControlCost.transferProfile limit frame data scratch stack).2 := by
  have hl:=WordHashPhysicalControl.load_refines base capacity limit frame data scratch stack physical h oldGeo
  generalize he : WordHashInteriorControlCost.loadRaw limit frame data scratch stack=loaded at hl
  generalize ha : WordHashPhysicalControl.load base limit frame scratch physical=actual at hl
  have hg:=WordHashPhysicalErase.guard_equal base capacity WordHashWordTransfer.missing loaded actual hl (by repeat' constructor)
  have hm:=WordHashWordFootprint.store_packet_equal actual.store loaded.store hl.registers
  have hmemory : (WordHashInteriorStore.machine loaded.store).memory=loaded.store.heap := rfl
  have hd : Rep base capacity loaded {data with memory:=loaded.store.heap} {physical with core:=actual} :=
    ⟨hl,h.oldHead,h.oldCount,h.newHead,h.newCount,hl.heap⟩
  have ql:=Nat.le_trans (WordHashPhysicalControlFrontCost.load_reference_charge base limit frame data scratch stack physical (by have hh:=oldGeo.literals;omega))
    (Nat.mul_le_mul_right _ transfer_factor_bounds.1)
  have qd:=Nat.le_trans (dual_reference_charge base capacity limit frame {data with memory:=loaded.store.heap} scratch
    (WordHashInteriorStore.machine loaded.store).packet.key (WordHashInteriorStore.machine loaded.store).packet.value loaded {physical with core:=actual} hd oldGeo newGeo
    (by rw [←he,WordHashInteriorControlCost.load_words];exact hs))
    (Nat.mul_le_mul_right _ transfer_factor_bounds.2)
  unfold transferProfile WordHashInteriorControlCost.transferProfile
  simp only [WordHashPhysicalControlFrontCost.load_erasure,←WordHashInteriorControlCost.load_erasure]
  rw [he,ha,hg]
  split
  · unfold transferFactor
    apply WordHashPhysicalEraseCallCost.absorb transferBody transferOverhead
      (WordHashInteriorControlCost.loadProfile limit frame data scratch stack).2
    · unfold transferOverhead;omega
    · omega
  · rw [hm,hmemory]
    unfold transferFactor
    apply WordHashPhysicalEraseCallCost.absorb transferBody transferOverhead
      ((WordHashInteriorControlCost.loadProfile limit frame data scratch stack).2+
        (WordHashInteriorControlCost.dualProfile limit frame {data with memory:=loaded.store.heap} scratch
          (WordHashInteriorStore.machine loaded.store).packet.key (WordHashInteriorStore.machine loaded.store).packet.value loaded).2)
    · rw [Nat.mul_add];unfold transferOverhead;omega
    · omega

def batchProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (remaining : Word width)
    (scratch : Packet width) (physical : State width) : Outcome width × Nat :=
  if hz : remaining.val=0 then (⟨physical,true⟩,8) else
    if physical.oldCount.val=0 then (⟨physical,true⟩,16) else
      let stepped:=transferProfile base limit frame scratch physical
      let tail:=batchProfile base limit frame (word width (remaining.val-1)) scratch stepped.1.state
      (⟨tail.1.state,true⟩,stepped.2+tail.2+64)
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)];omega

theorem batch_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (remaining : Word width)
    (scratch : Packet width) (physical : State width) :
    (batchProfile base limit frame remaining scratch physical).1=WordHashPhysicalControl.batch base limit frame remaining scratch physical := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining physical with
  | ind n ih =>
    subst n
    rw [batchProfile,WordHashPhysicalControl.batch_equation]
    by_cases hz : remaining.val=0
    · simp only [hz,dite_true]
    · simp only [hz,dite_false,transfer_erasure]
      split
      · rfl
      · have hd : (word width (remaining.val-1)).val<remaining.val := by
          rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
        rw [ih _ hd _ _ rfl]

theorem batch_factor_bounds : transferFactor≤batchFactor ∧ 64≤batchFactor := by unfold batchFactor;omega

theorem batch_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (remaining : Word width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(data.oldCount.val+1)≤capacity) :
    (batchProfile base limit frame remaining scratch physical).2≤batchFactor*
      (WordHashInteriorControlCost.batchProfile limit frame remaining data scratch stack).2 := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining data stack physical with
  | ind n ih =>
    subst n
    rw [batchProfile,WordHashInteriorControlCost.batchProfile]
    have hB:=batch_factor_bounds.2
    by_cases hz : remaining.val=0
    · simp only [hz,dite_true];omega
    · simp only [hz,dite_false]
      rw [h.oldCount]
      by_cases ho : data.oldCount.val=0
      · simp only [ho,ite_true];omega
      · simp only [ho,ite_false,transfer_erasure,←WordHashInteriorControlCost.transfer_erasure]
        have ht:=WordHashPhysicalControl.transfer_refines base capacity limit frame data scratch stack physical h oldGeo newGeo
          (WordHashPhysicalControl.word_budget base capacity stack.words data.oldCount oldGeo.fits hs)
        have hl:=WordHashPhysicalControl.transfer_old_le base capacity limit frame data scratch stack oldGeo
        have hw:=WordHashInteriorControlCost.transfer_words limit frame data scratch stack
        have qt:=Nat.le_trans (transfer_reference_charge base capacity limit frame data scratch stack physical h oldGeo newGeo
          (WordHashPhysicalControl.word_budget base capacity stack.words data.oldCount oldGeo.fits hs))
          (Nat.mul_le_mul_right _ batch_factor_bounds.1)
        generalize he : WordHashInteriorControlCost.transferRaw limit frame data scratch stack=step at ht hl hw ⊢
        generalize ha : WordHashPhysicalControl.transfer base limit frame scratch physical=actual at ht ⊢
        have hs' : step.1.words.length+8+4*(step.2.state.oldCount.val+1)≤capacity := by rw [hw];omega
        have hd : (word width (remaining.val-1)).val<remaining.val := by
          rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
        have tail:=ih _ hd _ step.2.state step.1 actual.state ht.1 hs' rfl
        simp only [Nat.mul_add]
        omega

theorem dual_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key value : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(word width (data.oldCount.val+1)).val≤capacity) :
    let expected:=(WordHashInteriorControlCost.dualProfile limit frame data scratch key value stack).1
    let actual:=(dualProfile base limit frame scratch key value physical).1
    (Rep base capacity expected.1 expected.2.state actual.state ∧ actual.accepted=expected.2.accepted) ∧
      (dualProfile base limit frame scratch key value physical).2≤dualFactor*(WordHashInteriorControlCost.dualProfile limit frame data scratch key value stack).2 := by
  dsimp only
  constructor
  · rw [←WordHashInteriorControlCost.dual_erasure,dual_erasure]
    exact WordHashPhysicalControl.dual_refines base capacity limit frame data scratch key value stack physical h oldGeo newGeo hs
  · exact dual_reference_charge base capacity limit frame data scratch key value stack physical h oldGeo newGeo hs

theorem erase_both_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hsOld : stack.words.length+8+4*(word width (data.oldCount.val+1)).val≤capacity)
    (hsNew : stack.words.length+8+4*(word width (data.newCount.val+1)).val≤capacity) :
    let expected:=(WordHashInteriorControlCost.eraseBothProfile limit frame data scratch key stack).1
    let actual:=(eraseBothProfile base limit frame scratch key physical).1
    (Rep base capacity expected.1 expected.2.state actual.state ∧ actual.accepted=expected.2.accepted) ∧
      (eraseBothProfile base limit frame scratch key physical).2≤dualFactor*(WordHashInteriorControlCost.eraseBothProfile limit frame data scratch key stack).2 := by
  dsimp only
  constructor
  · rw [←WordHashInteriorControlCost.erase_both_erasure,erase_both_erasure]
    exact WordHashPhysicalControl.erase_both_refines base capacity limit frame data scratch key stack physical h oldGeo newGeo hsOld hsNew
  · exact erase_both_reference_charge base capacity limit frame data scratch key stack physical h oldGeo newGeo hsOld hsNew

theorem transfer_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(word width (data.oldCount.val+1)).val≤capacity) :
    let expected:=(WordHashInteriorControlCost.transferProfile limit frame data scratch stack).1
    let actual:=(transferProfile base limit frame scratch physical).1
    (Rep base capacity expected.1 expected.2.state actual.state ∧ actual.accepted=expected.2.accepted) ∧
      (transferProfile base limit frame scratch physical).2≤transferFactor*(WordHashInteriorControlCost.transferProfile limit frame data scratch stack).2 := by
  dsimp only
  constructor
  · rw [←WordHashInteriorControlCost.transfer_erasure,transfer_erasure]
    exact WordHashPhysicalControl.transfer_refines base capacity limit frame data scratch stack physical h oldGeo newGeo hs
  · exact transfer_reference_charge base capacity limit frame data scratch stack physical h oldGeo newGeo hs

theorem batch_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (remaining : Word width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(data.oldCount.val+1)≤capacity) :
    let expected:=(WordHashInteriorControlCost.batchProfile limit frame remaining data scratch stack).1
    let actual:=(batchProfile base limit frame remaining scratch physical).1
    (Rep base capacity expected.1 expected.2.state actual.state ∧ actual.accepted=expected.2.accepted) ∧
      (batchProfile base limit frame remaining scratch physical).2≤batchFactor*(WordHashInteriorControlCost.batchProfile limit frame remaining data scratch stack).2 := by
  dsimp only
  constructor
  · rw [←WordHashInteriorControlCost.batch_erasure,batch_erasure]
    exact WordHashPhysicalControl.batch_refines base capacity limit frame remaining data scratch stack physical h oldGeo newGeo hs
  · exact batch_reference_charge base capacity limit frame remaining data scratch stack physical h oldGeo newGeo hs

end DynamicLexBFS.WordHashPhysicalControlCost
