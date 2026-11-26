module
public import WordHashPhysicalErase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalControl
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)
open WordHashPhysicalBank (Layout)

-- Four finite counter words accompany the single current RAM and stack.
-- There is no independent old/new heap field in the physical control state.
structure State (width : Nat) where
  core : WordHashPhysicalStack.State width
  oldHead : Word width
  oldCount : Word width
  newHead : Word width
  newCount : Word width

structure Rep {width : Nat} (base capacity : Nat) (stack : StackState width)
    (data : WordHashHeapMigration.State width) (physical : State width) : Prop where
  stack : WordHashPhysicalStack.Rep base capacity stack physical.core
  oldHead : physical.oldHead=data.oldHead
  oldCount : physical.oldCount=data.oldCount
  newHead : physical.newHead=data.newHead
  newCount : physical.newCount=data.newCount
  memory : ∀ a,WordHashPhysicalStack.outside base capacity a → physical.core.store.heap a=data.memory a

theorem incoming_heap {width : Nat} (base capacity : Nat) (stack : StackState width)
    (data : WordHashHeapMigration.State width) (physical : State width) (h : Rep base capacity stack data physical) :
    ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=data.memory a := by
  intro a ha
  exact (h.stack.heap a ha).symm.trans (h.memory a ha)

def put {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (key value : Word width) (core : WordHashPhysicalStack.State width) : WordHashPhysicalStack.State width :=
  let current:=WordHashPhysicalBank.refresh frame destination heads lives scratch core
  WordHashPhysicalBank.put base limit (WordHashFlatABI.view current.store).frame destination scratch key value current

theorem put_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key value : Word width)
    (stack : StackState width) (core : WordHashPhysicalStack.State width)
    (h : WordHashPhysicalStack.Rep base capacity stack core)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=bank.memory a)
    (geo : Layout base capacity limit frame destination) :
    WordHashPhysicalStack.Rep base capacity (WordHashInteriorControlCost.putRaw limit frame destination bank scratch key value stack)
      (put base limit frame destination bank.headCount bank.liveCount scratch key value core) := by
  have hr:=WordHashPhysicalBank.refresh_refines base capacity frame destination bank scratch stack core h hm
  have hf:=WordHashPhysicalErase.frame_equal base capacity _ _ hr
  unfold put WordHashInteriorControlCost.putRaw
  dsimp only
  rw [hf]
  apply WordHashPhysicalBank.put_refines base capacity _ _ _ bank.memory _ _ _ _ _ hr
  · intro a _;rw [WordHashPhysicalErase.refreshed_heap]
  · exact WordHashPhysicalErase.refreshed_layout base capacity limit frame destination bank scratch stack geo

def erase {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (key : Word width) (core : WordHashPhysicalStack.State width) : WordHashPhysicalErase.Outcome width :=
  let current:=WordHashPhysicalBank.refresh frame destination heads lives scratch core
  WordHashPhysicalErase.eraseOutcome base limit (WordHashFlatABI.view current.store).frame destination scratch key current

theorem erase_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width)
    (stack : StackState width) (core : WordHashPhysicalStack.State width)
    (h : WordHashPhysicalStack.Rep base capacity stack core)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=bank.memory a)
    (geo : Layout base capacity limit frame destination)
    (hs : stack.words.length+8+4*(word width (bank.liveCount.val+1)).val≤capacity) :
    let expected:=WordHashInteriorControlCost.eraseRaw limit frame destination bank scratch key stack
    let actual:=erase base limit frame destination bank.headCount bank.liveCount scratch key core
    WordHashPhysicalStack.Rep base capacity expected.1 actual.state ∧ actual.heads=expected.2.headCount ∧
      actual.lives=expected.2.liveCount ∧ (∀ a,WordHashPhysicalStack.outside base capacity a → actual.state.store.heap a=expected.2.memory a) := by
  have hr:=WordHashPhysicalBank.refresh_refines base capacity frame destination bank scratch stack core h hm
  have hf:=WordHashPhysicalErase.frame_equal base capacity _ _ hr
  unfold erase WordHashInteriorControlCost.eraseRaw
  dsimp only
  rw [hf]
  apply WordHashPhysicalErase.erase_outcome_refines base capacity _ _ _ bank.memory _ _ _ _ hr
  · intro a _;rw [WordHashPhysicalErase.refreshed_heap]
  · exact WordHashPhysicalErase.refreshed_layout base capacity limit frame destination bank scratch stack geo
  · simpa only [WordHashInteriorBankCost.refresh_words,WordHashPhysicalErase.refreshed_live] using hs

def returnedPacket {width : Nat} (core : WordHashPhysicalStack.State width) : Packet width :=
  (WordHashFlatCaller.decode core.store).savedPacket

theorem returned_packet {width : Nat} (base capacity : Nat) (stack : StackState width) (core : WordHashPhysicalStack.State width)
    (h : WordHashPhysicalStack.Rep base capacity stack core) :
    returnedPacket core=(WordHashInteriorControlCost.observation stack).1.packet := by
  change WordHashCallerLayout.packetView core.store.registers true=WordHashCallerLayout.packetView stack.store.registers true
  rw [h.registers]

structure Outcome (width : Nat) where
  state : State width
  accepted : Bool

def dual {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (key value : Word width) (physical : State width) : Outcome width :=
  let placed:=put base limit frame true physical.newHead physical.newCount scratch key value physical.core
  if (returnedPacket placed).answerTag.val=0 then ⟨{physical with core:=placed},false⟩ else
    let removed:=erase base limit frame false physical.oldHead physical.oldCount scratch key placed
    ⟨⟨removed.state,removed.heads,removed.lives,
        WordHashPhysicalErase.headCount placed,WordHashPhysicalErase.liveCount placed⟩,true⟩

theorem dual_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key value : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(word width (data.oldCount.val+1)).val≤capacity) :
    let expected:=WordHashInteriorControlCost.dualRaw limit frame data scratch key value stack
    let actual:=dual base limit frame scratch key value physical
    Rep base capacity expected.1 expected.2.state actual.state ∧ actual.accepted=expected.2.accepted := by
  let placed:=WordHashInteriorControlCost.putRaw limit frame true (WordHashHeapMigration.newState data) scratch key value stack
  let actual:=put base limit frame true physical.newHead physical.newCount scratch key value physical.core
  have hp : WordHashPhysicalStack.Rep base capacity placed actual := by
    dsimp only [actual];rw [h.newHead,h.newCount]
    exact put_refines base capacity limit frame true _ scratch key value stack physical.core h.stack (incoming_heap base capacity stack data physical h) newGeo
  have packet:=returned_packet base capacity placed actual hp
  have hc:=WordHashPhysicalErase.result_counters base capacity placed actual hp
  have hm : ∀ a,WordHashPhysicalStack.outside base capacity a → placed.store.heap a=(WordHashInteriorControlCost.observation placed).1.memory a := by intro a _;rfl
  unfold dual WordHashInteriorControlCost.dualRaw WordHashInteriorControl.value
  dsimp only
  rw [packet]
  dsimp only [placed]
  by_cases hz : (WordHashInteriorControlCost.observation placed).1.packet.answerTag.val=0
  · dsimp only [placed] at hz
    simp only [hz,ite_true]
    exact ⟨⟨hp,h.oldHead,h.oldCount,h.newHead,h.newCount,hp.heap⟩,True.intro⟩
  · dsimp only [placed] at hz
    simp only [hz,ite_false]
    have he:=erase_refines base capacity limit frame false
      (WordHashHeapMigration.oldState (WordHashHeapMigration.installNew data (WordHashWordInsert.result (WordHashInteriorControlCost.observation placed).1)))
      scratch key placed actual hp hm oldGeo
      (by simpa only [placed,WordHashHeapMigration.oldState,WordHashHeapMigration.installNew,WordHashInteriorControlCost.put_words] using hs)
    dsimp only at he
    rw [h.oldHead,h.oldCount]
    exact ⟨⟨he.1,he.2.1,he.2.2.1,hc.1,hc.2,he.2.2.2⟩,True.intro⟩

def eraseBoth {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (key : Word width) (physical : State width) : Outcome width :=
  let first:=erase base limit frame false physical.oldHead physical.oldCount scratch key physical.core
  let second:=erase base limit frame true physical.newHead physical.newCount scratch key first.state
  ⟨⟨second.state,first.heads,first.lives,second.heads,second.lives⟩,true⟩

theorem erase_both_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hsOld : stack.words.length+8+4*(word width (data.oldCount.val+1)).val≤capacity)
    (hsNew : stack.words.length+8+4*(word width (data.newCount.val+1)).val≤capacity) :
    let expected:=WordHashInteriorControlCost.eraseBothRaw limit frame data scratch key stack
    let actual:=eraseBoth base limit frame scratch key physical
    Rep base capacity expected.1 expected.2.state actual.state ∧ actual.accepted=expected.2.accepted := by
  have h1:=erase_refines base capacity limit frame false (WordHashHeapMigration.oldState data) scratch key stack physical.core h.stack
    (incoming_heap base capacity stack data physical h) oldGeo hsOld
  let first:=WordHashInteriorControlCost.eraseRaw limit frame false (WordHashHeapMigration.oldState data) scratch key stack
  let actual:=erase base limit frame false data.oldHead data.oldCount scratch key physical.core
  have hm : ∀ a,WordHashPhysicalStack.outside base capacity a → first.1.store.heap a=first.2.memory a := by
    intro a ha
    exact (h1.1.heap a ha).symm.trans (h1.2.2.2 a ha)
  have h2:=erase_refines base capacity limit frame true (WordHashHeapMigration.newState (WordHashHeapMigration.installOld data first.2))
    scratch key first.1 actual.state h1.1 hm newGeo
    (by simpa only [WordHashHeapMigration.newState,WordHashHeapMigration.installOld,first,WordHashInteriorControlCost.erase_words] using hsNew)
  unfold eraseBoth WordHashInteriorControlCost.eraseBothRaw
  dsimp only
  rw [h.oldHead,h.oldCount,h.newHead,h.newCount]
  exact ⟨⟨h2.1,h1.2.1,h1.2.2.1,h2.2.1,h2.2.2.1,h2.2.2.2⟩,rfl⟩

def loadReady {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (physical : State width) : WordHashPhysicalStack.State width :=
  let current:=WordHashPhysicalBank.refresh frame false physical.oldHead physical.oldCount scratch physical.core
  let ready:=WordHashPhysicalBank.setup limit (WordHashFlatABI.view current.store).frame false scratch physical.oldCount (word width 0) (word width 0) current
  WordHashPhysicalStack.execute base (.wordCode WordHashInteriorControlCost.cursorCode) ready

theorem load_ready_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (geo : Layout base capacity limit frame false) :
    WordHashPhysicalStack.Rep base capacity (WordHashInteriorControlCost.loadReadyRaw limit frame data scratch stack)
      (loadReady base limit frame scratch physical) := by
  have hr:=WordHashPhysicalBank.refresh_refines base capacity frame false (WordHashHeapMigration.oldState data) scratch stack physical.core h.stack
    (incoming_heap base capacity stack data physical h)
  have hf:=WordHashPhysicalErase.frame_equal base capacity _ _ hr
  dsimp only [WordHashHeapMigration.oldState] at hf
  have hi:=WordHashPhysicalBank.setup_refines base capacity limit
    (WordHashFlatABI.view (WordHashInteriorBankCost.refreshRaw frame false (WordHashHeapMigration.oldState data) scratch stack).store).frame
    false data.memory scratch data.oldCount (word width 0) (word width 0) _ _ hr
    (by intro a _;rw [WordHashPhysicalErase.refreshed_heap];rfl)
  unfold loadReady WordHashInteriorControlCost.loadReadyRaw
  dsimp only
  rw [h.oldHead,h.oldCount,hf]
  apply WordHashWordFootprint.word_instruction_refines base capacity WordHashInteriorControlCost.cursorCode _ _ hi geo.fits
  change WordHashWordFootprint.Within _ (WordHashWordFootprint.expression _ _ (.metadata .live))
  rw [WordHashBankFootprint.read_free_nil _ _ (.metadata .live) True.intro]
  exact WordHashWordFootprint.within_nil _

def load {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (physical : State width) : WordHashPhysicalStack.State width :=
  WordHashPhysicalStack.execute base (.wordCode WordHashWordRecordLoad.loadCode) (loadReady base limit frame scratch physical)

theorem load_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (geo : Layout base capacity limit frame false) :
    WordHashPhysicalStack.Rep base capacity (WordHashInteriorControlCost.loadRaw limit frame data scratch stack)
      (load base limit frame scratch physical) := by
  have hr:=load_ready_refines base capacity limit frame data scratch stack physical h geo
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame false geo
  have hc:=(WordHashInteriorControlCost.load_ready_input limit frame data scratch stack geo.literals hw.2.2).1
  exact WordHashWordFootprint.record_instruction_refines base capacity _ _ _ _ _ _ hr geo.fits hc hw.1 hw.2.1
    (by have h:=geo.literals;omega)

def transfer {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width)
    (scratch : Packet width) (physical : State width) : Outcome width :=
  let loaded:=load base limit frame scratch physical
  if WordHashInteriorStore.test WordHashWordTransfer.missing loaded.store then ⟨{physical with core:=loaded},false⟩ else
    dual base limit frame scratch (WordHashInteriorStore.machine loaded.store).packet.key
      (WordHashInteriorStore.machine loaded.store).packet.value {physical with core:=loaded}

theorem transfer_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(word width (data.oldCount.val+1)).val≤capacity) :
    let expected:=WordHashInteriorControlCost.transferRaw limit frame data scratch stack
    let actual:=transfer base limit frame scratch physical
    Rep base capacity expected.1 expected.2.state actual.state ∧ actual.accepted=expected.2.accepted := by
  have hl:=load_refines base capacity limit frame data scratch stack physical h oldGeo
  generalize he : WordHashInteriorControlCost.loadRaw limit frame data scratch stack=loaded at hl
  generalize ha : load base limit frame scratch physical=actual at hl
  have hg:=WordHashPhysicalErase.guard_equal base capacity WordHashWordTransfer.missing loaded actual hl (by repeat' constructor)
  have hm:=WordHashWordFootprint.store_packet_equal actual.store loaded.store hl.registers
  have hd : Rep base capacity loaded {data with memory:=loaded.store.heap} {physical with core:=actual} :=
    ⟨hl,h.oldHead,h.oldCount,h.newHead,h.newCount,hl.heap⟩
  have ht:=dual_refines base capacity limit frame {data with memory:=loaded.store.heap} scratch
    (WordHashInteriorStore.machine loaded.store).packet.key (WordHashInteriorStore.machine loaded.store).packet.value loaded {physical with core:=actual} hd oldGeo newGeo
    (by rw [←he,WordHashInteriorControlCost.load_words];exact hs)
  unfold transfer WordHashInteriorControlCost.transferRaw
  dsimp only
  rw [he,ha,hg]
  split
  · exact ⟨hd,rfl⟩
  · rw [hm]
    exact ht

theorem plant_kernel_live {width : Nat} (start cap : Nat) (initialized live : Word width) (machine : WordHashWordProgram.Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (WordHashWordProgram.run (WordHashWordFields.environment width start cap initialized live) WordHashWordPlant.code machine).1.packet.fuel=live := by
  rw [WordHashWordPlant.code,WordHashWordHeads.sequence_state,WordHashWordHeads.sequence_state,
    WordHashWordPlant.record_refinement start cap initialized live _ hf hw]
  exact WordHashWordInsert.fuel_frame _ _ _ (by repeat' constructor)

theorem bank_plant_live {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) (stack : StackState width)
    (geo : Layout base capacity limit frame destination) :
    (WordHashInteriorEraseCost.result (WordHashInteriorBankCost.plantRaw limit frame destination heap scratch location key value stack)).liveCount=
      WordHashControlFrames.live frame destination := by
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame destination geo
  have hc:=WordHashPhysicalBank.hashed_context limit frame destination heap scratch key value location .fuel stack geo.literals hw.2.2
  unfold WordHashInteriorEraseCost.result WordHashInteriorBankCost.plantRaw
  rw [WordHashInteriorBankCost.return_machine]
  change (WordHashInteriorStore.machine (WordHashInteriorStore.run WordHashWordPlant.code _)).packet.fuel=_
  rw [WordHashInteriorStore.machine_run,WordHashErasedWordProgram.run_erasure,hc]
  exact plant_kernel_live _ _ _ _ _ hw.2.1 (by have h:=geo.literals;omega)

theorem bank_close_live {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (stack : StackState width)
    (geo : Layout base capacity limit frame destination) :
    (WordHashInteriorEraseCost.result (WordHashInteriorBankCost.closeRaw limit frame destination heap scratch stack)).liveCount=
      word width ((WordHashControlFrames.live frame destination).val-1) := by
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame destination geo
  have hc:=WordHashPhysicalBank.setup_context limit frame destination heap scratch (WordHashControlFrames.live frame destination) (word width 0) (word width 0) stack geo.literals hw.2.2
  unfold WordHashInteriorEraseCost.result WordHashInteriorBankCost.closeRaw
  rw [WordHashInteriorBankCost.return_machine]
  change (WordHashInteriorStore.machine (WordHashInteriorStore.run WordHashWordPlant.closeCode _)).packet.fuel=_
  rw [WordHashInteriorStore.machine_run,WordHashErasedWordProgram.run_erasure,hc,
    (WordHashWordPlant.close_refinement _ _ _ _ _ (by have h:=geo.literals;omega)).1]

theorem callback_plant_live {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) (stack : StackState width)
    (geo : Layout base capacity limit frame destination) :
    (WordHashInteriorEraseCost.result (WordHashInteriorEraseCost.plantRaw limit frame destination bank scratch location key value stack)).liveCount=bank.liveCount := by
  unfold WordHashInteriorEraseCost.plantRaw
  rw [bank_plant_live base capacity _ _ _ _ _ _ _ _ _ (WordHashPhysicalErase.refreshed_layout base capacity limit frame destination bank scratch stack geo),
    WordHashPhysicalErase.refreshed_live]

theorem callback_close_live {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (stack : StackState width)
    (geo : Layout base capacity limit frame destination) :
    (WordHashInteriorEraseCost.result (WordHashInteriorEraseCost.closeRaw limit frame destination bank scratch stack)).liveCount=word width (bank.liveCount.val-1) := by
  unfold WordHashInteriorEraseCost.closeRaw
  rw [bank_close_live base capacity _ _ _ _ _ _ (WordHashPhysicalErase.refreshed_layout base capacity limit frame destination bank scratch stack geo),
    WordHashPhysicalErase.refreshed_live]

theorem found_live {width : Nat} (last : Bool) (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (stack : StackState width)
    (geo : Layout base capacity limit frame destination) :
    (WordHashInteriorEraseCost.result (WordHashInteriorEraseCost.foundRaw last limit frame destination bank scratch stack)).liveCount=word width (bank.liveCount.val-1) := by
  let first:=WordHashInteriorEraseCost.protectedRaw WordHashInteriorEraseCost.saveCode limit frame destination bank scratch (stack.store.registers (.argument .live)) stack
  have h1:=WordHashPhysicalErase.protected_live false base capacity limit frame destination bank scratch (stack.store.registers (.argument .live)) stack geo
  have h2:=WordHashPhysicalErase.protected_live true base capacity limit frame destination (WordHashInteriorEraseCost.result first) scratch first.saved.key first geo
  simp only [WordHashPhysicalErase.savedCode,Bool.false_eq_true,ite_false,ite_true] at h1 h2
  dsimp only [first] at h2
  unfold WordHashInteriorEraseCost.foundRaw
  dsimp only
  split
  · rw [callback_close_live base capacity _ _ _ _ _ _ geo,h1]
  · rw [callback_close_live base capacity _ _ _ _ _ _ geo,
      callback_plant_live base capacity _ _ _ _ _ _ _ _ _ geo,h2,h1]

theorem inside_live_le {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (stack : StackState width) (geo : Layout base capacity limit frame destination) :
    (WordHashInteriorEraseCost.insideRaw limit frame destination scratch stack).2.liveCount.val≤
      (WordHashInteriorStore.context stack.store).live.val := by
  unfold WordHashInteriorEraseCost.insideRaw
  dsimp only
  split
  · change (WordHashInteriorEraseCost.currentBank (WordHashInteriorEraseCost.searchedRaw stack)).liveCount.val≤_
    rw [WordHashInteriorEraseCost.searched_bank]
    exact Nat.le_refl _
  · split
    · change (WordHashInteriorEraseCost.currentBank (WordHashInteriorEraseCost.loadedRaw (WordHashInteriorEraseCost.searchedRaw stack))).liveCount.val≤_
      rw [WordHashInteriorEraseCost.loaded_bank,WordHashInteriorEraseCost.searched_bank]
      exact Nat.le_refl _
    · rw [found_live _ base capacity _ _ _ _ _ _ geo,WordHashInteriorEraseCost.loaded_bank,WordHashInteriorEraseCost.searched_bank]
      rw [word_value width _ (by have h:=(WordHashInteriorStore.context stack.store).live.isLt;change (WordHashInteriorStore.context stack.store).live.val-1<2^width;omega)]
      exact Nat.sub_le _ _

theorem bank_erase_live_le {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (stack : StackState width)
    (geo : Layout base capacity limit frame destination) :
    (WordHashInteriorEraseCost.eraseRaw limit frame destination heap scratch key stack).2.liveCount.val≤
      (WordHashControlFrames.live frame destination).val := by
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame destination geo
  have hc:=WordHashPhysicalBank.hashed_context limit frame destination heap scratch (WordHashControlFrames.live frame destination) key (word width 0) .value stack geo.literals hw.2.2
  unfold WordHashInteriorEraseCost.eraseRaw
  generalize he : WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch (WordHashControlFrames.live frame destination) key (word width 0) .value stack=ready at hc
  have hi:=inside_live_le base capacity limit frame destination scratch ready geo
  rw [hc] at hi
  exact hi

theorem erase_live_le {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (stack : StackState width)
    (geo : Layout base capacity limit frame destination) :
    (WordHashInteriorControlCost.eraseRaw limit frame destination bank scratch key stack).2.liveCount.val≤bank.liveCount.val := by
  unfold WordHashInteriorControlCost.eraseRaw
  have gr:=WordHashPhysicalErase.refreshed_layout base capacity limit frame destination bank scratch stack geo
  have hi:=bank_erase_live_le base capacity limit
    (WordHashFlatABI.view (WordHashInteriorBankCost.refreshRaw frame destination bank scratch stack).store).frame
    destination bank.memory scratch key (WordHashInteriorBankCost.refreshRaw frame destination bank scratch stack) gr
  exact Nat.le_trans hi (Nat.le_of_eq (congrArg Fin.val (WordHashPhysicalErase.refreshed_live frame destination bank scratch stack)))

theorem dual_old_le {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (key value : Word width) (stack : StackState width)
    (geo : Layout base capacity limit frame false) :
    (WordHashInteriorControlCost.dualRaw limit frame data scratch key value stack).2.state.oldCount.val≤data.oldCount.val := by
  unfold WordHashInteriorControlCost.dualRaw
  dsimp only
  split
  · exact Nat.le_refl _
  · exact erase_live_le base capacity limit frame false _ scratch key _ geo

theorem transfer_old_le {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width) (stack : StackState width)
    (geo : Layout base capacity limit frame false) :
    (WordHashInteriorControlCost.transferRaw limit frame data scratch stack).2.state.oldCount.val≤data.oldCount.val := by
  unfold WordHashInteriorControlCost.transferRaw
  dsimp only
  split
  · exact Nat.le_refl _
  · exact dual_old_le base capacity limit frame _ scratch _ _ _ geo

theorem word_budget {width : Nat} (base capacity : Nat) (words : List (Word width)) (count : Word width)
    (hw : base+capacity<2^width) (hs : words.length+8+4*(count.val+1)≤capacity) :
    words.length+8+4*(word width (count.val+1)).val≤capacity := by
  rw [word_value width _ (by omega)]
  exact hs

-- The worker returns only the current state; no suspended returned-state
-- projection is retained across a recursive migration step.
def drain {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (remaining : Word width)
    (scratch : Packet width) (physical : State width) : State width :=
  if hz : remaining.val=0 then physical else
    if physical.oldCount.val=0 then physical else
      drain base limit frame (word width (remaining.val-1)) scratch (transfer base limit frame scratch physical).state
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)];omega

def batch {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (remaining : Word width)
    (scratch : Packet width) (physical : State width) : Outcome width :=
  ⟨drain base limit frame remaining scratch physical,true⟩

theorem batch_equation {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (remaining : Word width)
    (scratch : Packet width) (physical : State width) :
    batch base limit frame remaining scratch physical=
      if _hz : remaining.val=0 then ⟨physical,true⟩ else
        if physical.oldCount.val=0 then ⟨physical,true⟩ else
          let tail:=batch base limit frame (word width (remaining.val-1)) scratch (transfer base limit frame scratch physical).state
          ⟨tail.state,true⟩ := by
  unfold batch
  rw [drain]
  by_cases hz : remaining.val=0
  · simp only [hz,dite_true]
  · simp only [hz,dite_false]
    split <;> rfl

theorem batch_accepted {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (remaining : Word width)
    (scratch : Packet width) (physical : State width) : (batch base limit frame remaining scratch physical).accepted=true := rfl

theorem batch_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (remaining : Word width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(data.oldCount.val+1)≤capacity) :
    let expected:=WordHashInteriorControlCost.batchRaw limit frame remaining data scratch stack
    let actual:=batch base limit frame remaining scratch physical
    Rep base capacity expected.1 expected.2.state actual.state ∧ actual.accepted=expected.2.accepted := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining data stack physical with
  | ind n ih =>
    subst n
    rw [batch_equation,WordHashInteriorControlCost.batchRaw]
    by_cases hz : remaining.val=0
    · simp only [hz,dite_true]
      exact ⟨h,True.intro⟩
    · simp only [hz,dite_false]
      rw [h.oldCount]
      by_cases ho : data.oldCount.val=0
      · simp only [ho,ite_true]
        exact ⟨h,True.intro⟩
      · simp only [ho,ite_false]
        have ht:=transfer_refines base capacity limit frame data scratch stack physical h oldGeo newGeo
          (word_budget base capacity stack.words data.oldCount oldGeo.fits hs)
        have hl:=transfer_old_le base capacity limit frame data scratch stack oldGeo
        have hw:=WordHashInteriorControlCost.transfer_words limit frame data scratch stack
        generalize he : WordHashInteriorControlCost.transferRaw limit frame data scratch stack=step at ht hl hw
        generalize ha : transfer base limit frame scratch physical=actual at ht
        have hnxt : step.1.words.length+8+4*(step.2.state.oldCount.val+1)≤capacity := by
          rw [hw];omega
        have hd : (word width (remaining.val-1)).val<remaining.val := by
          rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
        have tail:=ih _ hd _ step.2.state step.1 actual.state ht.1 hnxt rfl
        exact ⟨tail.1,True.intro⟩

theorem batch_returns_sp {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (remaining : Word width)
    (data : WordHashHeapMigration.State width) (scratch : Packet width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack data physical)
    (oldGeo : Layout base capacity limit frame false) (newGeo : Layout base capacity limit frame true)
    (hs : stack.words.length+8+4*(data.oldCount.val+1)≤capacity) :
    (batch base limit frame remaining scratch physical).state.core.sp=physical.core.sp := by
  have ht:=(batch_refines base capacity limit frame remaining data scratch stack physical h oldGeo newGeo hs).1
  apply Fin.ext
  rw [ht.stack.height,WordHashInteriorControlCost.batch_words,h.stack.height]

end DynamicLexBFS.WordHashPhysicalControl
