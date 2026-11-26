module
public import WordHashPhysicalBank

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalErase
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashPhysicalBank (Layout)

theorem frame_equal {width : Nat} (base capacity : Nat) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) :
    (WordHashFlatABI.view physical.store).frame=(WordHashFlatABI.view logical.store).frame := by
  change WordHashCallerLayout.frameView physical.store.registers .current=WordHashCallerLayout.frameView logical.store.registers .current
  rw [h.registers]

theorem refresh_updated {width : Nat} (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (logical : StackState width) :
    (WordHashFlatABI.view (WordHashInteriorBankCost.refreshRaw frame destination bank scratch logical).store).frame=
      WordHashFrameCounters.update frame destination bank := by
  rw [WordHashInteriorBankCost.refresh_frame,WordHashInteriorBank.refresh_erasure,
    (WordHashABIBank.refresh_refinement frame destination bank scratch).1]

theorem refreshed_layout {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (logical : StackState width)
    (geo : Layout base capacity limit frame destination) :
    Layout base capacity limit (WordHashFlatABI.view (WordHashInteriorBankCost.refreshRaw frame destination bank scratch logical).store).frame destination := by
  rw [refresh_updated]
  refine ⟨geo.fits,geo.pastBanks,?_,geo.literals⟩
  rw [(WordHashFrameCounters.static_fields frame destination destination bank).2.1]
  exact geo.selected

theorem refreshed_live {width : Nat} (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (logical : StackState width) :
    WordHashControlFrames.live (WordHashFlatABI.view (WordHashInteriorBankCost.refreshRaw frame destination bank scratch logical).store).frame destination=bank.liveCount := by
  rw [refresh_updated]
  cases destination <;> rfl

theorem refreshed_heap {width : Nat} (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (logical : StackState width) :
    (WordHashInteriorBankCost.refreshRaw frame destination bank scratch logical).store.heap=bank.memory := by
  rw [WordHashInteriorBankCost.refresh_store,WordHashInteriorPorts.heap_preserved]

def unlink {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (headCount liveCount : Word width) (scratch : Packet width) (key : Word width) (state : State width) : State width :=
  let current:=WordHashPhysicalBank.refresh frame destination headCount liveCount scratch state
  WordHashPhysicalBank.unlink base limit (WordHashFlatABI.view current.store).frame destination scratch key current

theorem unlink_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a)
    (geo : Layout base capacity limit frame destination)
    (hs : logical.words.length+4+4*(word width (bank.liveCount.val+1)).val≤capacity) :
    Rep base capacity (WordHashInteriorEraseCost.unlinkRaw limit frame destination bank scratch key logical)
      (unlink base limit frame destination bank.headCount bank.liveCount scratch key physical) := by
  have hr:=WordHashPhysicalBank.refresh_refines base capacity frame destination bank scratch logical physical h hm
  have hf:=frame_equal base capacity _ _ hr
  unfold unlink WordHashInteriorEraseCost.unlinkRaw
  dsimp only
  rw [hf]
  apply WordHashPhysicalBank.unlink_refines base capacity _ _ _ bank.memory _ _ _ _ hr
  · intro a _;rw [refreshed_heap]
  · exact refreshed_layout base capacity limit frame destination bank scratch logical geo
  · simpa only [WordHashInteriorBankCost.refresh_words,refreshed_live] using hs

def plant {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (headCount liveCount : Word width) (scratch : Packet width) (location key value : Word width) (state : State width) : State width :=
  let current:=WordHashPhysicalBank.refresh frame destination headCount liveCount scratch state
  WordHashPhysicalBank.plant base limit (WordHashFlatABI.view current.store).frame destination scratch location key value current

theorem plant_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a)
    (geo : Layout base capacity limit frame destination) :
    Rep base capacity (WordHashInteriorEraseCost.plantRaw limit frame destination bank scratch location key value logical)
      (plant base limit frame destination bank.headCount bank.liveCount scratch location key value physical) := by
  have hr:=WordHashPhysicalBank.refresh_refines base capacity frame destination bank scratch logical physical h hm
  have hf:=frame_equal base capacity _ _ hr
  unfold plant WordHashInteriorEraseCost.plantRaw
  dsimp only
  rw [hf]
  apply WordHashPhysicalBank.plant_refines base capacity _ _ _ bank.memory _ _ _ _ _ _ hr
  · intro a _;rw [refreshed_heap]
  · exact refreshed_layout base capacity limit frame destination bank scratch logical geo

def close {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (headCount liveCount : Word width) (scratch : Packet width) (state : State width) : State width :=
  let current:=WordHashPhysicalBank.refresh frame destination headCount liveCount scratch state
  WordHashPhysicalBank.close base limit (WordHashFlatABI.view current.store).frame destination scratch current

theorem close_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a)
    (geo : Layout base capacity limit frame destination) :
    Rep base capacity (WordHashInteriorEraseCost.closeRaw limit frame destination bank scratch logical)
      (close base limit frame destination bank.headCount bank.liveCount scratch physical) := by
  have hr:=WordHashPhysicalBank.refresh_refines base capacity frame destination bank scratch logical physical h hm
  have hf:=frame_equal base capacity _ _ hr
  unfold close WordHashInteriorEraseCost.closeRaw
  dsimp only
  rw [hf]
  apply WordHashPhysicalBank.close_refines base capacity _ _ _ bank.memory _ _ _ hr
  · intro a _;rw [refreshed_heap]
  · exact refreshed_layout base capacity limit frame destination bank scratch logical geo

def savedCode (again : Bool) : List WordHashInteriorUnlinkCost.Instruction :=
  if again then WordHashInteriorEraseCost.resaveCode else WordHashInteriorEraseCost.saveCode

theorem saved_only (again : Bool) : WordHashPhysicalStack.codeOnly (savedCode again) := by cases again <;> repeat' constructor
theorem saved_pushes (again : Bool) : WordHashInteriorStackPeak.pushCount (savedCode again)=4 := by cases again <;> rfl
theorem saved_length {width : Nat} (again : Bool) (logical : StackState width) :
    (WordHashInteriorUnlinkCost.run (savedCode again) logical).words.length=logical.words.length+4 := by
  cases again
  · simp only [savedCode,Bool.false_eq_true,ite_false];rw [WordHashInteriorEraseCost.save_output];simp only [WordHashInteriorUnlinkCost.encodeSaved,List.length_cons,List.length_nil,List.length_append];omega
  · simp only [savedCode,ite_true];rw [WordHashInteriorEraseCost.resave_output];simp only [WordHashInteriorUnlinkCost.encodeSaved,List.length_cons,List.length_nil,List.length_append];omega

def protectedCall {width : Nat} (again : Bool) (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (headCount liveCount : Word width) (scratch : Packet width) (key : Word width) (state : State width) : State width :=
  let pushed:=WordHashPhysicalStack.run base (savedCode again) state
  let out:=unlink base limit frame destination headCount liveCount scratch key pushed
  WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.popCode out

theorem protected_refines {width : Nat} (again : Bool) (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a)
    (geo : Layout base capacity limit frame destination)
    (hs : logical.words.length+8+4*(word width (bank.liveCount.val+1)).val≤capacity) :
    Rep base capacity (WordHashInteriorEraseCost.protectedRaw (savedCode again) limit frame destination bank scratch key logical)
      (protectedCall again base limit frame destination bank.headCount bank.liveCount scratch key physical) := by
  have hp:=WordHashPhysicalStack.run_refines base capacity (savedCode again) logical physical h (saved_only again) geo.fits
    (by rw [saved_pushes];omega)
  have hm' : ∀ a,WordHashPhysicalStack.outside base capacity a → (WordHashInteriorUnlinkCost.run (savedCode again) logical).store.heap a=bank.memory a := by
    cases again <;> exact hm
  have hu:=unlink_refines base capacity limit frame destination bank scratch key _ _ hp hm' geo (by rw [saved_length];omega)
  exact WordHashPhysicalStack.run_refines base capacity WordHashInteriorUnlinkCost.popCode _ _ hu (by repeat' constructor) geo.fits
    (by simpa only [WordHashInteriorUnlinkCost.popCode,WordHashInteriorStackPeak.pushCount,WordHashInteriorStackPeak.pushes,Nat.add_zero] using hu.fits)

theorem chain_live {width : Nat} (state : WordHashFlatCaller.Store width) :
    (WordHashWordInsert.result (WordHashInteriorStore.machine (WordHashInteriorKernels.unlinkChain state))).liveCount=
      (WordHashInteriorStore.context state).live := by
  rw [WordHashInteriorKernels.unlink_chain_machine]
  unfold WordHashErasedKernels.unlinkChain
  change (WordHashErasedWordProgram.run _ WordHashWordHeadWrite.writeHeadCode _).packet.fuel=_
  rw [WordHashErasedWordProgram.run_erasure]
  exact WordHashWordInsert.fuel_frame _ _ _ (by repeat' constructor)

theorem callback_live {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (logical : StackState width)
    (geo : Layout base capacity limit frame destination) :
    (WordHashInteriorEraseCost.result (WordHashInteriorEraseCost.unlinkRaw limit frame destination bank scratch key logical)).liveCount=bank.liveCount := by
  let current:=WordHashInteriorBankCost.refreshRaw frame destination bank scratch logical
  let f:=(WordHashFlatABI.view current.store).frame
  have gr:=refreshed_layout base capacity limit frame destination bank scratch logical geo
  have hw:=WordHashPhysicalBank.layout_window base capacity limit f destination gr
  change (WordHashWordInsert.result (WordHashInteriorBankCost.returnedMachine
    (WordHashInteriorBankCost.unlinkRaw limit f destination bank.memory scratch key current))).liveCount=_
  rw [WordHashInteriorBankCost.unlinkRaw,WordHashInteriorBankCost.return_machine,
    WordHashInteriorKernelCost.chain_store,chain_live,
    WordHashPhysicalBank.hashed_context limit f destination bank.memory scratch (WordHashControlFrames.live f destination) key (word width 0) .value current gr.literals hw.2.2]
  exact refreshed_live frame destination bank scratch logical

theorem protected_live {width : Nat} (again : Bool) (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (logical : StackState width)
    (geo : Layout base capacity limit frame destination) :
    (WordHashInteriorEraseCost.result (WordHashInteriorEraseCost.protectedRaw (savedCode again) limit frame destination bank scratch key logical)).liveCount=bank.liveCount := by
  have hc:=callback_live base capacity limit frame destination bank scratch key logical geo
  rw [WordHashInteriorEraseCost.unlink_result] at hc
  cases again
  · have ho:=WordHashInteriorEraseCost.protected_output WordHashInteriorEraseCost.saveCode limit frame destination bank scratch key logical
      (WordHashInteriorEraseCost.payload logical) (congrArg StackState.words (WordHashInteriorEraseCost.save_output logical))
    change (WordHashInteriorEraseCost.result (WordHashInteriorEraseCost.protectedRaw WordHashInteriorEraseCost.saveCode limit frame destination bank scratch key logical)).liveCount=_
    rw [ho.2.2];exact hc
  · have ho:=WordHashInteriorEraseCost.protected_output WordHashInteriorEraseCost.resaveCode limit frame destination bank scratch key logical
      logical.saved (congrArg StackState.words (WordHashInteriorEraseCost.resave_output logical))
    change (WordHashInteriorEraseCost.result (WordHashInteriorEraseCost.protectedRaw WordHashInteriorEraseCost.resaveCode limit frame destination bank scratch key logical)).liveCount=_
    rw [ho.2.2];exact hc

def headCount {width : Nat} (state : State width) : Word width := state.store.registers (.packet true .nodeTag)
def liveCount {width : Nat} (state : State width) : Word width := state.store.registers (.packet true .fuel)

theorem result_counters {width : Nat} (base capacity : Nat) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) :
    headCount physical=(WordHashInteriorEraseCost.result logical).headCount ∧
      liveCount physical=(WordHashInteriorEraseCost.result logical).liveCount := by
  change physical.store.registers (.packet true .nodeTag)=logical.store.registers (.packet true .nodeTag) ∧
    physical.store.registers (.packet true .fuel)=logical.store.registers (.packet true .fuel)
  rw [h.registers];exact ⟨rfl,rfl⟩

def found {width : Nat} (last : Bool) (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heads lives : Word width) (scratch : Packet width) (state : State width) : State width :=
  let first:=protectedCall false base limit frame destination heads lives scratch (state.store.registers (.argument .live)) state
  if last then close base limit frame destination (headCount first) (liveCount first) scratch first else
    let second:=protectedCall true base limit frame destination (headCount first) (liveCount first) scratch first.saved.key first
    let planted:=plant base limit frame destination (headCount second) (liveCount second) scratch second.saved.address second.saved.key second.saved.value second
    close base limit frame destination (headCount planted) (liveCount planted) scratch planted

theorem found_refines {width : Nat} (last : Bool) (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=bank.memory a)
    (geo : Layout base capacity limit frame destination)
    (hs : logical.words.length+8+4*(word width (bank.liveCount.val+1)).val≤capacity) :
    Rep base capacity (WordHashInteriorEraseCost.foundRaw last limit frame destination bank scratch logical)
      (found last base limit frame destination bank.headCount bank.liveCount scratch physical) := by
  let first:=WordHashInteriorEraseCost.protectedRaw (savedCode false) limit frame destination bank scratch (logical.store.registers (.argument .live)) logical
  let actual:=protectedCall false base limit frame destination bank.headCount bank.liveCount scratch (physical.store.registers (.argument .live)) physical
  have h1 : Rep base capacity first actual := by
    dsimp only [first,actual];rw [h.registers]
    exact protected_refines false base capacity limit frame destination bank scratch _ _ _ h hm geo hs
  have hc1:=result_counters base capacity first actual h1
  have hl1 : (WordHashInteriorEraseCost.result first).liveCount=bank.liveCount := protected_live false base capacity limit frame destination bank scratch _ logical geo
  have hw1 : first.words=logical.words :=
    (WordHashInteriorEraseCost.protected_output (savedCode false) limit frame destination bank scratch _ logical (WordHashInteriorEraseCost.payload logical)
      (congrArg StackState.words (WordHashInteriorEraseCost.save_output logical))).2.1
  have h2:=protected_refines true base capacity limit frame destination (WordHashInteriorEraseCost.result first) scratch first.saved.key first actual h1 (by intro a _;rfl) geo
    (by rw [hl1,hw1];exact hs)
  unfold found WordHashInteriorEraseCost.foundRaw
  change Rep base capacity (if last then _ else _) (if last then _ else _)
  cases last
  · dsimp only [Bool.false_eq_true,ite_false]
    change Rep base capacity _ (close base limit frame destination _ _ scratch
      (plant base limit frame destination _ _ scratch _ _ _ (protectedCall true base limit frame destination _ _ scratch _ actual)))
    rw [hc1.1,hc1.2,h1.saved]
    let second:=WordHashInteriorEraseCost.protectedRaw (savedCode true) limit frame destination (WordHashInteriorEraseCost.result first) scratch first.saved.key first
    let actual2:=protectedCall true base limit frame destination (WordHashInteriorEraseCost.result first).headCount (WordHashInteriorEraseCost.result first).liveCount scratch first.saved.key actual
    have hc2:=result_counters base capacity second actual2 h2
    rw [hc2.1,hc2.2,h2.saved]
    have hp:=plant_refines base capacity limit frame destination (WordHashInteriorEraseCost.result second) scratch second.saved.address second.saved.key second.saved.value second actual2 h2 (by intro a _;rfl) geo
    have hcp:=result_counters base capacity _ _ hp
    rw [hcp.1,hcp.2]
    exact close_refines base capacity limit frame destination _ scratch _ _ hp (by intro a _;rfl) geo
  · dsimp only [ite_true]
    change Rep base capacity _ (close base limit frame destination (headCount actual) (liveCount actual) scratch actual)
    rw [hc1.1,hc1.2]
    exact close_refines base capacity limit frame destination _ scratch first actual h1 (by intro a _;rfl) geo

def searched {width : Nat} (base : Nat) (state : State width) : State width :=
  WordHashPhysicalKernels.query base (WordHashPhysicalStack.run base WordHashInteriorEraseCost.originalCode state)

theorem searched_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hl : 7<2^width) :
    Rep base capacity (WordHashInteriorEraseCost.searchedRaw logical) (searched base physical) := by
  have hi:=WordHashPhysicalStack.run_refines base capacity WordHashInteriorEraseCost.originalCode logical physical h (by repeat' constructor) hw
    (by simpa only [WordHashInteriorEraseCost.originalCode,WordHashInteriorStackPeak.pushCount,WordHashInteriorStackPeak.pushes,Nat.add_zero] using h.fits)
  exact WordHashPhysicalKernels.query_refines base capacity start cap initialized live _ _ hi hw hc hb hf hl

def located {width : Nat} (state : State width) : State width :=
  {state with cursor:=WordHashInteriorStore.evaluate WordHashInteriorEraseCost.locationExpr state.store}

theorem located_refines {width : Nat} (base capacity : Nat) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) :
    Rep base capacity (WordHashInteriorEraseCost.locationRaw logical) (located physical) := by
  exact ⟨h.registers,h.saved,WordHashPhysicalCaller.word_expression_equal base capacity _ logical physical h (by repeat' constructor),h.height,h.fits,h.stack,h.heap⟩

def loaded {width : Nat} (base : Nat) (state : State width) : State width :=
  WordHashPhysicalStack.execute base (.wordCode WordHashInteriorErase.tailCode) (located state)

theorem loaded_refines {width : Nat} (base capacity start cap : Nat) (initialized live : Word width)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hw : base+capacity<2^width)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment width start cap initialized live)
    (hb : start+7*cap≤base) (hf : start+7*cap<2^width) (hl : 7<2^width) :
    Rep base capacity (WordHashInteriorEraseCost.loadedRaw logical) (loaded base physical) := by
  apply WordHashWordFootprint.word_instruction_refines base capacity WordHashInteriorErase.tailCode _ _ (located_refines base capacity logical physical h) hw
  change WordHashWordFootprint.Within _ (WordHashWordFootprint.accesses (WordHashInteriorStore.context logical.store) _ _)
  rw [hc]
  have safe : WordHashBankFootprint.Safe start cap initialized live WordHashInteriorErase.tailCode :=
    WordHashBankFootprint.safe_sequence start cap initialized live _ _
      (WordHashBankFootprint.safe_assign start cap initialized live .cursor (.metadata .live) True.intro)
      (WordHashBankFootprint.safe_load start cap initialized live hf hl)
  intro a hm
  have hi:=safe (WordHashInteriorStore.machine logical.store) a hm
  exact Or.inl (by unfold WordHashWordFootprint.interval at hi;omega)

theorem guard_equal {width : Nat} (base capacity : Nat) (guard : WordHashWordProgram.Test)
    (logical : StackState width) (physical : State width) (h : Rep base capacity logical physical)
    (hg : WordHashBankFootprint.GuardFree guard) :
    WordHashInteriorStore.test guard physical.store=WordHashInteriorStore.test guard logical.store := by
  cases guard with
  | equal left right =>
    change decide ((WordHashInteriorStore.evaluate left physical.store).val=(WordHashInteriorStore.evaluate right physical.store).val)=
      decide ((WordHashInteriorStore.evaluate left logical.store).val=(WordHashInteriorStore.evaluate right logical.store).val)
    rw [WordHashPhysicalCaller.word_expression_equal base capacity _ logical physical h hg.1,
      WordHashPhysicalCaller.word_expression_equal base capacity _ logical physical h hg.2]
  | less left right =>
    change decide ((WordHashInteriorStore.evaluate left physical.store).val<(WordHashInteriorStore.evaluate right physical.store).val)=
      decide ((WordHashInteriorStore.evaluate left logical.store).val<(WordHashInteriorStore.evaluate right logical.store).val)
    rw [WordHashPhysicalCaller.word_expression_equal base capacity _ logical physical h hg.1,
      WordHashPhysicalCaller.word_expression_equal base capacity _ logical physical h hg.2]

def isLast {width : Nat} (state : State width) : Bool :=
  decide (state.cursor.val=(WordHashInteriorStore.evaluate WordHashInteriorEraseCost.lastSlotExpr state.store).val)

theorem last_equal {width : Nat} (base capacity : Nat) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) : isLast physical=WordHashInteriorEraseCost.isLast logical := by
  unfold isLast WordHashInteriorEraseCost.isLast
  rw [h.cursor,WordHashPhysicalCaller.word_expression_equal base capacity _ logical physical h (by repeat' constructor)]

def inside {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : State width) : State width :=
  let queried:=searched base state
  if WordHashInteriorStore.test WordHashWordErase.missing queried.store then queried else
    let tail:=loaded base queried
    if WordHashInteriorStore.test WordHashWordErase.loadMissing tail.store then tail else
      found (isLast tail) base limit frame destination
        (WordHashInteriorStore.context tail.store).initialized (WordHashInteriorStore.context tail.store).live scratch tail

theorem inside_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (geo : Layout base capacity limit frame destination)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment width (WordHashABIBank.start limit frame destination)
      (WordHashControlFrames.capacity frame destination).val (WordHashControlFrames.head frame destination) (WordHashControlFrames.live frame destination))
    (hs : logical.words.length+8+4*(word width ((WordHashInteriorStore.context logical.store).live.val+1)).val≤capacity) :
    Rep base capacity (WordHashInteriorEraseCost.insideRaw limit frame destination scratch logical).1
      (inside base limit frame destination scratch physical) := by
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame destination geo
  have hq:=searched_refines base capacity _ _ _ _ logical physical h geo.fits hc hw.1 hw.2.1 (by have h:=geo.literals;omega)
  have hqctx : WordHashInteriorStore.context (WordHashInteriorEraseCost.searchedRaw logical).store=WordHashInteriorStore.context logical.store := by
    rw [WordHashInteriorEraseCost.searched_store,WordHashInteriorErase.queried_context]
  have ht:=loaded_refines base capacity _ _ _ _ _ _ hq geo.fits (hqctx.trans hc) hw.1 hw.2.1 (by have h:=geo.literals;omega)
  have hg1:=guard_equal base capacity WordHashWordErase.missing _ _ hq (by repeat' constructor)
  have hg2:=guard_equal base capacity WordHashWordErase.loadMissing _ _ ht (by repeat' constructor)
  unfold inside WordHashInteriorEraseCost.insideRaw
  dsimp only
  rw [hg1,hg2]
  split
  · exact hq
  · split
    · exact ht
    · rw [last_equal base capacity _ _ ht,
        WordHashWordFootprint.store_context_equal _ _ ht.registers]
      exact found_refines _ base capacity limit frame destination _ scratch _ _ ht (by intro a _;rfl) geo
        (by simpa only [WordHashInteriorEraseCost.currentBank,WordHashInteriorEraseCost.loaded_words,
          WordHashInteriorEraseCost.searched_words,WordHashInteriorEraseCost.loaded_store,WordHashInteriorErase.tail_context,
          WordHashInteriorEraseCost.searched_store,WordHashInteriorErase.queried_context] using hs)

def erase {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width) (state : State width) : State width :=
  inside base limit frame destination scratch
    (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word width 0) .value state)

theorem erase_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : Layout base capacity limit frame destination)
    (hs : logical.words.length+8+4*(word width ((WordHashControlFrames.live frame destination).val+1)).val≤capacity) :
    Rep base capacity (WordHashInteriorEraseCost.eraseRaw limit frame destination heap scratch key logical).1
      (erase base limit frame destination scratch key physical) := by
  have hr:=WordHashPhysicalBank.hashed_refines base capacity limit frame destination heap scratch (WordHashControlFrames.live frame destination) key (word width 0) .value logical physical h hm
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame destination geo
  have hc:=WordHashPhysicalBank.hashed_context limit frame destination heap scratch (WordHashControlFrames.live frame destination) key (word width 0) .value logical geo.literals hw.2.2
  exact inside_refines base capacity limit frame destination scratch _ _ hr geo hc
    (by rw [hc,WordHashInteriorBankCost.hashed_words];exact hs)

theorem erase_returns_sp {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : Layout base capacity limit frame destination)
    (hs : logical.words.length+8+4*(word width ((WordHashControlFrames.live frame destination).val+1)).val≤capacity) :
    (erase base limit frame destination scratch key physical).sp=physical.sp := by
  have ho:=erase_refines base capacity limit frame destination heap scratch key logical physical h hm geo hs
  apply Fin.ext
  rw [ho.height,WordHashInteriorEraseCost.erase_words,h.height]

-- Only the current state and two returned words cross the physical API.
-- No logical heap snapshot or ready output bank is a runtime argument.
structure Outcome (width : Nat) where
  state : State width
  heads : Word width
  lives : Word width

def currentOutcome {width : Nat} (state : State width) : Outcome width :=
  ⟨state,(WordHashInteriorStore.context state.store).initialized,(WordHashInteriorStore.context state.store).live⟩
def returnedOutcome {width : Nat} (state : State width) : Outcome width := ⟨state,headCount state,liveCount state⟩

def insideOutcome {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : State width) : Outcome width :=
  let queried:=searched base state
  if WordHashInteriorStore.test WordHashWordErase.missing queried.store then currentOutcome queried else
    let tail:=loaded base queried
    if WordHashInteriorStore.test WordHashWordErase.loadMissing tail.store then currentOutcome tail else
      returnedOutcome (found (isLast tail) base limit frame destination
        (WordHashInteriorStore.context tail.store).initialized (WordHashInteriorStore.context tail.store).live scratch tail)

theorem inside_heap {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (logical : StackState width) :
    (WordHashInteriorEraseCost.insideRaw limit frame destination scratch logical).2.memory=
      (WordHashInteriorEraseCost.insideRaw limit frame destination scratch logical).1.store.heap := by
  unfold WordHashInteriorEraseCost.insideRaw
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem inside_outcome_state {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (physical : State width) :
    (insideOutcome base limit frame destination scratch physical).state=inside base limit frame destination scratch physical := by
  unfold insideOutcome inside
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem inside_outcome_counters {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (geo : Layout base capacity limit frame destination)
    (hc : WordHashInteriorStore.context logical.store=WordHashWordFields.environment width (WordHashABIBank.start limit frame destination)
      (WordHashControlFrames.capacity frame destination).val (WordHashControlFrames.head frame destination) (WordHashControlFrames.live frame destination))
    (hs : logical.words.length+8+4*(word width ((WordHashInteriorStore.context logical.store).live.val+1)).val≤capacity) :
    let expected:=WordHashInteriorEraseCost.insideRaw limit frame destination scratch logical
    let actual:=insideOutcome base limit frame destination scratch physical
    actual.heads=expected.2.headCount ∧ actual.lives=expected.2.liveCount := by
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame destination geo
  have hq:=searched_refines base capacity _ _ _ _ logical physical h geo.fits hc hw.1 hw.2.1 (by have h:=geo.literals;omega)
  have hqctx : WordHashInteriorStore.context (WordHashInteriorEraseCost.searchedRaw logical).store=WordHashInteriorStore.context logical.store := by
    rw [WordHashInteriorEraseCost.searched_store,WordHashInteriorErase.queried_context]
  have ht:=loaded_refines base capacity _ _ _ _ _ _ hq geo.fits (hqctx.trans hc) hw.1 hw.2.1 (by have h:=geo.literals;omega)
  have hg1:=guard_equal base capacity WordHashWordErase.missing _ _ hq (by repeat' constructor)
  have hg2:=guard_equal base capacity WordHashWordErase.loadMissing _ _ ht (by repeat' constructor)
  have ho:=inside_refines base capacity limit frame destination scratch logical physical h geo hc hs
  unfold insideOutcome WordHashInteriorEraseCost.insideRaw
  dsimp only
  rw [hg1,hg2]
  split
  · change (WordHashInteriorStore.context (searched base physical).store).initialized=_ ∧
      (WordHashInteriorStore.context (searched base physical).store).live=_
    rw [WordHashWordFootprint.store_context_equal _ _ hq.registers]
    exact ⟨rfl,rfl⟩
  · split
    · change (WordHashInteriorStore.context (loaded base (searched base physical)).store).initialized=_ ∧
        (WordHashInteriorStore.context (loaded base (searched base physical)).store).live=_
      rw [WordHashWordFootprint.store_context_equal _ _ ht.registers]
      exact ⟨rfl,rfl⟩
    · rename_i hmissing htail
      unfold inside WordHashInteriorEraseCost.insideRaw at ho
      dsimp only at ho
      rw [hg1,hg2] at ho
      simp only [hmissing,htail] at ho
      exact result_counters base capacity _ _ ho

def eraseOutcome {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width) (state : State width) : Outcome width :=
  insideOutcome base limit frame destination scratch
    (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word width 0) .value state)

theorem erase_outcome_state {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width) (physical : State width) :
    (eraseOutcome base limit frame destination scratch key physical).state=erase base limit frame destination scratch key physical :=
  inside_outcome_state base limit frame destination scratch _

theorem erase_outcome_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical)
    (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : Layout base capacity limit frame destination)
    (hs : logical.words.length+8+4*(word width ((WordHashControlFrames.live frame destination).val+1)).val≤capacity) :
    let expected:=WordHashInteriorEraseCost.eraseRaw limit frame destination heap scratch key logical
    let actual:=eraseOutcome base limit frame destination scratch key physical
    Rep base capacity expected.1 actual.state ∧
      actual.heads=expected.2.headCount ∧ actual.lives=expected.2.liveCount ∧
      (∀ a,WordHashPhysicalStack.outside base capacity a → actual.state.store.heap a=expected.2.memory a) := by
  have hr:=WordHashPhysicalBank.hashed_refines base capacity limit frame destination heap scratch (WordHashControlFrames.live frame destination) key (word width 0) .value logical physical h hm
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame destination geo
  have hc:=WordHashPhysicalBank.hashed_context limit frame destination heap scratch (WordHashControlFrames.live frame destination) key (word width 0) .value logical geo.literals hw.2.2
  have ho:=erase_refines base capacity limit frame destination heap scratch key logical physical h hm geo hs
  have counters:=inside_outcome_counters base capacity limit frame destination scratch _ _ hr geo hc
    (by rw [hc,WordHashInteriorBankCost.hashed_words];exact hs)
  dsimp only
  refine ⟨?_,counters.1,counters.2,?_⟩
  · rw [erase_outcome_state];exact ho
  · intro a ha
    rw [erase_outcome_state]
    rw [WordHashInteriorEraseCost.eraseRaw,inside_heap]
    exact ho.heap a ha

end DynamicLexBFS.WordHashPhysicalErase
