module
public import WordHashInteriorEraseCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorControlCost
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)
open WordHashHeapMigration (State oldState newState installOld installNew)

-- These selectors execute the concrete bank procedures and their refreshed
-- current counters. Physical caller parameter/result placement is separate.
def observation {width : Nat} (state : StackState width) :=
  (WordHashInteriorBankCost.returnedMachine state,WordHashInteriorBankCost.returnedFuel state)

def putRaw {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key value : Word width) (stack : StackState width) : StackState width :=
  let current:=WordHashInteriorBankCost.refreshRaw template destination data scratch stack
  WordHashInteriorBankCost.putRaw limit (WordHashFlatABI.view current.store).frame destination data.memory scratch key value current

def putProfile {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key value : Word width) (stack : StackState width) : (StackState width) × Nat :=
  let current:=WordHashInteriorBankCost.refreshProfile template destination data scratch stack
  let out:=WordHashInteriorBankCost.putProfile limit (WordHashFlatABI.view current.1.store).frame destination data.memory scratch key value current.1
  (out.1,current.2+out.2+1)

theorem put_erasure {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key value : Word width) (stack : StackState width) :
    putRaw limit template destination data scratch key value stack=(putProfile limit template destination data scratch key value stack).1 := by
  simp only [putRaw,putProfile,←WordHashInteriorBankCost.refresh_erasure,←WordHashInteriorBankCost.put_erasure]

theorem put_result {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key value : Word width) (stack : StackState width) :
    observation (putRaw limit template destination data scratch key value stack)=WordHashInteriorControl.put limit template destination data scratch key value := by
  simp only [putRaw,observation,WordHashInteriorBankCost.put_result,WordHashInteriorBankCost.refresh_frame,WordHashInteriorControl.put]

theorem put_words {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key value : Word width) (stack : StackState width) :
    (putRaw limit template destination data scratch key value stack).words=stack.words := by
  rw [putRaw,WordHashInteriorBankCost.put_words,WordHashInteriorBankCost.refresh_words]

theorem put_work {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key value : Word width) (stack : StackState width) :
    (putProfile limit template destination data scratch key value stack).2≤8192*(WordHashABIControl.put (WordHashABIErase.program width) limit template destination data scratch key value).work := by
  have hr:=WordHashInteriorBankCost.refresh_charge template destination data scratch stack
  have hb:=WordHashInteriorBankCost.put_work limit (WordHashInteriorBank.refresh template destination data scratch) destination data.memory scratch key value
    (WordHashInteriorBankCost.refreshRaw template destination data scratch stack)
  unfold putProfile WordHashABIControl.put
  dsimp only [WordHashABIErase.program]
  simp only [←WordHashInteriorBankCost.refresh_erasure,WordHashInteriorBankCost.refresh_frame]
  rw [WordHashInteriorBank.refresh_erasure] at hb
  rw [WordHashInteriorBank.refresh_erasure,(WordHashABIBank.refresh_refinement template destination data scratch).2]
  omega

def eraseRaw {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (stack : StackState width) : StackState width × WordHashHeapPut.State width :=
  let current:=WordHashInteriorBankCost.refreshRaw template destination data scratch stack
  WordHashInteriorEraseCost.eraseRaw limit (WordHashFlatABI.view current.store).frame destination data.memory scratch key current

def eraseProfile {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (stack : StackState width) : (StackState width × WordHashHeapPut.State width) × Nat :=
  let current:=WordHashInteriorBankCost.refreshProfile template destination data scratch stack
  let out:=WordHashInteriorEraseCost.eraseProfile limit (WordHashFlatABI.view current.1.store).frame destination data.memory scratch key current.1
  (out.1,current.2+out.2+1)

theorem erase_erasure {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (stack : StackState width) :
    eraseRaw limit template destination data scratch key stack=(eraseProfile limit template destination data scratch key stack).1 := by
  simp only [eraseRaw,eraseProfile,←WordHashInteriorBankCost.refresh_erasure,←WordHashInteriorEraseCost.erase_erasure]

theorem erase_result {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (stack : StackState width) :
    (eraseRaw limit template destination data scratch key stack).2=WordHashInteriorControl.erase limit template destination data scratch key := by
  simp only [eraseRaw,WordHashInteriorEraseCost.erase_result,WordHashInteriorBankCost.refresh_frame,WordHashInteriorControl.erase]

theorem erase_words {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (stack : StackState width) :
    (eraseRaw limit template destination data scratch key stack).1.words=stack.words := by
  rw [eraseRaw,WordHashInteriorEraseCost.erase_words,WordHashInteriorBankCost.refresh_words]

theorem erase_work {width : Nat} (limit : Word width) (template : Frame width) (destination : Bool)
    (data : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (stack : StackState width) :
    (eraseProfile limit template destination data scratch key stack).2≤8192*(WordHashABIControl.erase (WordHashABIErase.program width) limit template destination data scratch key).1.work := by
  have hr:=WordHashInteriorBankCost.refresh_charge template destination data scratch stack
  have hb:=WordHashInteriorEraseCost.erase_work limit (WordHashInteriorBank.refresh template destination data scratch) destination data.memory scratch key
    (WordHashInteriorBankCost.refreshRaw template destination data scratch stack)
  unfold eraseProfile WordHashABIControl.erase
  dsimp only [WordHashABIErase.program]
  simp only [←WordHashInteriorBankCost.refresh_erasure,WordHashInteriorBankCost.refresh_frame]
  rw [WordHashInteriorBank.refresh_erasure] at hb
  rw [WordHashInteriorBank.refresh_erasure,(WordHashABIBank.refresh_refinement template destination data scratch).2]
  omega

def dualRaw {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) (stack : StackState width) : StackState width × WordHashInteriorControl.Outcome width :=
  let placed:=putRaw limit template true (newState state) scratch key value stack
  match WordHashInteriorControl.value (observation placed) with
  | none => (placed,⟨{state with memory:=(observation placed).1.memory},false⟩)
  | some stored =>
    let both:=installNew state stored
    let removed:=eraseRaw limit template false (oldState both) scratch key placed
    (removed.1,⟨installOld both removed.2,true⟩)

def dualProfile {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) (stack : StackState width) : (StackState width × WordHashInteriorControl.Outcome width) × Nat :=
  let placed:=putProfile limit template true (newState state) scratch key value stack
  let common:=30+placed.2+4
  match WordHashInteriorControl.value (observation placed.1) with
  | none => ((placed.1,⟨{state with memory:=(observation placed.1).1.memory},false⟩),common+8)
  | some stored =>
    let both:=installNew state stored
    let removed:=eraseProfile limit template false (oldState both) scratch key placed.1
    ((removed.1.1,⟨installOld both removed.1.2,true⟩),common+4+30+removed.2+4+8)

theorem dual_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) (stack : StackState width) :
    dualRaw limit template state scratch key value stack=(dualProfile limit template state scratch key value stack).1 := by
  simp only [dualRaw,dualProfile,←put_erasure,←erase_erasure]
  split <;> rfl

theorem dual_result {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) (stack : StackState width) :
    (dualRaw limit template state scratch key value stack).2=WordHashInteriorControl.dual limit template state scratch key value := by
  simp only [dualRaw,WordHashInteriorControl.dual,put_result,erase_result]
  split <;> simp_all only []

theorem dual_words {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) (stack : StackState width) :
    (dualRaw limit template state scratch key value stack).1.words=stack.words := by
  unfold dualRaw
  dsimp only
  split
  · exact put_words limit template true (newState state) scratch key value stack
  · rw [erase_words,put_words]

theorem dual_work {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) (stack : StackState width) :
    (dualProfile limit template state scratch key value stack).2≤
      8192*(WordHashABIControl.dual (WordHashABIErase.program width) limit template state scratch key value).work := by
  have hp:=put_work limit template true (newState state) scratch key value stack
  unfold dualProfile WordHashABIControl.dual
  dsimp only
  simp only [←put_erasure,put_result,WordHashInteriorControl.put_erasure,WordHashInteriorControl.value_projection]
  split
  · simp_all only []
    omega
  · rename_i stored hstored
    have he:=erase_work limit template false (oldState (installNew state stored)) scratch key
      (putRaw limit template true (newState state) scratch key value stack)
    simp_all only []
    omega

def eraseBothRaw {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) (stack : StackState width) : StackState width × WordHashInteriorControl.Outcome width :=
  let first:=eraseRaw limit template false (oldState state) scratch key stack
  let both:=installOld state first.2
  let second:=eraseRaw limit template true (newState both) scratch key first.1
  (second.1,⟨installNew both second.2,true⟩)

def eraseBothProfile {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) (stack : StackState width) : (StackState width × WordHashInteriorControl.Outcome width) × Nat :=
  let first:=eraseProfile limit template false (oldState state) scratch key stack
  let both:=installOld state first.1.2
  let second:=eraseProfile limit template true (newState both) scratch key first.1.1
  ((second.1.1,⟨installNew both second.1.2,true⟩),30+first.2+4+30+second.2+4+8)

theorem erase_both_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) (stack : StackState width) :
    eraseBothRaw limit template state scratch key stack=(eraseBothProfile limit template state scratch key stack).1 := by
  simp only [eraseBothRaw,eraseBothProfile,←erase_erasure]

theorem erase_both_result {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) (stack : StackState width) :
    (eraseBothRaw limit template state scratch key stack).2=WordHashInteriorControl.eraseBoth limit template state scratch key := by
  simp only [eraseBothRaw,WordHashInteriorControl.eraseBoth,erase_result]

theorem erase_both_words {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) (stack : StackState width) :
    (eraseBothRaw limit template state scratch key stack).1.words=stack.words := by
  simp only [eraseBothRaw,erase_words]

theorem erase_both_work {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) (stack : StackState width) :
    (eraseBothProfile limit template state scratch key stack).2≤
      8192*(WordHashABIControl.eraseBoth (WordHashABIErase.program width) limit template state scratch key).work := by
  have h1:=erase_work limit template false (oldState state) scratch key stack
  let first:=eraseRaw limit template false (oldState state) scratch key stack
  have h2:=erase_work limit template true (newState (installOld state first.2)) scratch key first.1
  have hd : first.2=(WordHashABIControl.erase (WordHashABIErase.program width) limit template false (oldState state) scratch key).1.bank :=
    (erase_result limit template false (oldState state) scratch key stack).trans
      (WordHashInteriorControl.erase_erasure limit template false (oldState state) scratch key)
  rw [hd] at h2
  unfold eraseBothProfile WordHashABIControl.eraseBoth
  dsimp only
  simp only [←erase_erasure]
  change 30+(eraseProfile limit template false (oldState state) scratch key stack).2+4+30+
    (eraseProfile limit template true (newState (installOld state first.2)) scratch key first.1).2+4+8≤_
  rw [hd]
  omega

-- Transfer load input uses the same actual refresh/setup paths as the bank
-- calls. Its only hypotheses below are the existing word-width/address bounds.
def transferContext {width : Nat} (limit : Word width) (template : Frame width) (state : State width) :=
  WordHashWordFields.environment width (WordHashFramedBank.start limit template false)
    (WordHashControlFrames.capacity template false).val state.oldHead state.oldCount

def cursorCode : WordHashWordProgram.Code := .assign .cursor (.metadata .live)

def loadReadyRaw {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) : StackState width :=
  let refreshed:=WordHashInteriorBankCost.refreshRaw template false (oldState state) scratch stack
  let ready:=WordHashInteriorBankCost.setupRaw limit (WordHashFlatABI.view refreshed.store).frame false state.memory scratch
    state.oldCount (word width 0) (word width 0) refreshed
  WordHashInteriorUnlinkCost.execute (.wordCode cursorCode) ready

def loadReadyProfile {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) : StackState width × Nat :=
  let refreshed:=WordHashInteriorBankCost.refreshProfile template false (oldState state) scratch stack
  let ready:=WordHashInteriorBankCost.setupProfile limit (WordHashFlatABI.view refreshed.1.store).frame false state.memory scratch
    state.oldCount (word width 0) (word width 0) refreshed.1
  (WordHashInteriorUnlinkCost.execute (.wordCode cursorCode) ready.1,
    refreshed.2+ready.2+WordHashInteriorUnlinkCost.instructionWork (.wordCode cursorCode) ready.1+2)

theorem load_ready_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) :
    loadReadyRaw limit template state scratch stack=(loadReadyProfile limit template state scratch stack).1 := by
  simp only [loadReadyRaw,loadReadyProfile,←WordHashInteriorBankCost.refresh_erasure,←WordHashInteriorBankCost.setup_erasure]

theorem load_ready_words {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) :
    (loadReadyRaw limit template state scratch stack).words=stack.words := rfl

theorem load_ready_work {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) : (loadReadyProfile limit template state scratch stack).2≤607 := by
  have hr:=WordHashInteriorBankCost.refresh_charge template false (oldState state) scratch stack
  have hs:=WordHashInteriorBankCost.setup_work limit
    (WordHashFlatABI.view (WordHashInteriorBankCost.refreshRaw template false (oldState state) scratch stack).store).frame
    false state.memory scratch state.oldCount (word width 0) (word width 0)
    (WordHashInteriorBankCost.refreshRaw template false (oldState state) scratch stack)
  unfold loadReadyProfile
  dsimp only
  simp only [←WordHashInteriorBankCost.refresh_erasure]
  have hc : ∀ s : StackState width,WordHashInteriorUnlinkCost.instructionWork (.wordCode cursorCode) s=2 := by
    intro s
    rw [WordHashInteriorUnlinkCost.instructionWork,WordHashInteriorStore.exact_work]
    rfl
  rw [hc]
  omega

theorem load_ready_input {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    WordHashInteriorStore.context (loadReadyRaw limit template state scratch stack).store=transferContext limit template state ∧
    WordHashInteriorStore.machine (loadReadyRaw limit template state scratch stack).store=WordHashWordTransfer.tailInput state := by
  let frame:=WordHashFrameCounters.update template false (oldState state)
  have hf : (WordHashFlatABI.view (WordHashInteriorBankCost.refreshRaw template false (oldState state) scratch stack).store).frame=frame :=
    (WordHashInteriorBankCost.refresh_frame template false (oldState state) scratch stack).trans
      ((WordHashInteriorBank.refresh_erasure template false (oldState state) scratch).trans
        (WordHashABIBank.refresh_refinement template false (oldState state) scratch).1)
  have ha:=WordHashMaterializedSetup.assemble_erasure limit frame false state.memory scratch state.oldCount (word width 0) (word width 0)
  have hs:=WordHashABICallSetup.assemble_refinement limit frame false state.memory scratch state.oldCount (word width 0) (word width 0) hw hb
  have hc : WordHashInteriorStore.context (WordHashMaterializedSetup.prepared limit frame false state.memory scratch state.oldCount (word width 0) (word width 0))=transferContext limit template state := by
    change (WordHashMaterializedSetup.assemble limit frame false state.memory scratch state.oldCount (word width 0) (word width 0)).context=_
    rw [ha.1,hs.1,WordHashFramedBank.context_environment]
    rfl
  have hm : WordHashInteriorStore.machine (WordHashMaterializedSetup.prepared limit frame false state.memory scratch state.oldCount (word width 0) (word width 0))=
      WordHashWordErase.entry (oldState state) (word width 0) state.oldCount (word width 0) (word width 0) := by
    change (WordHashMaterializedSetup.assemble limit frame false state.memory scratch state.oldCount (word width 0) (word width 0)).machine=_
    rw [ha.2.2,hs.2.2.1]
    rfl
  unfold loadReadyRaw
  simp only [WordHashInteriorUnlinkCost.execute,WordHashInteriorStore.context_run,WordHashInteriorStore.machine_run,
    WordHashInteriorBankCost.setup_store,hf,hc,hm]
  exact ⟨True.intro,rfl⟩

def loadRaw {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) : StackState width :=
  WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordRecordLoad.loadCode) (loadReadyRaw limit template state scratch stack)

def loadProfile {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) : StackState width × Nat :=
  let ready:=loadReadyProfile limit template state scratch stack
  (WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordRecordLoad.loadCode) ready.1,
    ready.2+WordHashInteriorUnlinkCost.instructionWork (.wordCode WordHashWordRecordLoad.loadCode) ready.1+1)

theorem load_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) : loadRaw limit template state scratch stack=(loadProfile limit template state scratch stack).1 := by
  simp only [loadRaw,loadProfile,←load_ready_erasure]

theorem load_words {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) : (loadRaw limit template state scratch stack).words=stack.words := by
  change (loadReadyRaw limit template state scratch stack).words=stack.words
  exact load_ready_words limit template state scratch stack

theorem load_observation {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    WordHashInteriorStore.context (loadRaw limit template state scratch stack).store=transferContext limit template state ∧
    WordHashInteriorStore.machine (loadRaw limit template state scratch stack).store=
      (WordHashWordProgram.run (transferContext limit template state) WordHashWordRecordLoad.loadCode (WordHashWordTransfer.tailInput state)).1 := by
  have h:=load_ready_input limit template state scratch stack hw hb
  simp only [loadRaw,WordHashInteriorUnlinkCost.execute,WordHashInteriorStore.context_run,WordHashInteriorStore.machine_run,h.1,h.2,
    WordHashErasedWordProgram.run_erasure] <;> trivial

theorem load_work {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (loadProfile limit template state scratch stack).2≤608+
      (WordHashWordProgram.run (transferContext limit template state) WordHashWordRecordLoad.loadCode (WordHashWordTransfer.tailInput state)).2 := by
  have h:=load_ready_input limit template state scratch stack hw hb
  have hr:=load_ready_work limit template state scratch stack
  unfold loadProfile
  dsimp only
  simp only [←load_ready_erasure,WordHashInteriorUnlinkCost.instructionWork,WordHashInteriorStore.exact_work,h.1,h.2]
  omega

def transferRaw {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) : StackState width × WordHashInteriorControl.Outcome width :=
  let loaded:=loadRaw limit template state scratch stack
  let current:=WordHashInteriorStore.machine loaded.store
  if WordHashInteriorStore.test WordHashWordTransfer.missing loaded.store then
    (loaded,⟨{state with memory:=current.memory},false⟩)
  else dualRaw limit template {state with memory:=current.memory} scratch current.packet.key current.packet.value loaded

def transferProfile {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) : (StackState width × WordHashInteriorControl.Outcome width) × Nat :=
  let loaded:=loadProfile limit template state scratch stack
  let current:=WordHashInteriorStore.machine loaded.1.store
  let base:=loaded.2+WordHashWordProgram.testWork WordHashWordTransfer.missing+1
  if WordHashInteriorStore.test WordHashWordTransfer.missing loaded.1.store then
    ((loaded.1,⟨{state with memory:=current.memory},false⟩),base+8)
  else
    let changed:=dualProfile limit template {state with memory:=current.memory} scratch current.packet.key current.packet.value loaded.1
    (changed.1,base+4+changed.2+2+8)

theorem transfer_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) : transferRaw limit template state scratch stack=(transferProfile limit template state scratch stack).1 := by
  simp only [transferRaw,transferProfile,←load_erasure,←dual_erasure]
  split <;> rfl

theorem transfer_words {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) : (transferRaw limit template state scratch stack).1.words=stack.words := by
  unfold transferRaw
  dsimp only
  split
  · exact load_words limit template state scratch stack
  · rw [dual_words,load_words]

theorem transfer_result {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (transferRaw limit template state scratch stack).2=WordHashInteriorControl.transfer limit template state scratch := by
  have h:=load_observation limit template state scratch stack hw hb
  simp only [transferRaw,WordHashInteriorControl.transfer,WordHashInteriorStore.test_refinement,h.1,h.2,
    WordHashErasedWordProgram.test_erasure,WordHashErasedWordProgram.run_erasure,transferContext]
  split
  · simp_all
  · simp_all [dual_result]

theorem transfer_work {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (transferProfile limit template state scratch stack).2≤
      8192*(WordHashABIControl.transfer (WordHashABIErase.program width) limit template state scratch).work := by
  let loaded:=loadRaw limit template state scratch stack
  let current:=WordHashInteriorStore.machine loaded.store
  have h:=load_observation limit template state scratch stack hw hb
  have hl:=load_work limit template state scratch stack hw hb
  have hd:=dual_work limit template {state with memory:=current.memory} scratch current.packet.key current.packet.value loaded
  simp only [current,loaded,h.2] at hd
  unfold transferProfile WordHashABIControl.transfer
  dsimp only
  simp only [←load_erasure,WordHashInteriorStore.test_refinement,h.1,h.2,WordHashErasedWordProgram.test_erasure,WordHashWordProgram.test_work]
  split
  · simp_all [transferContext]
    omega
  · simp_all [transferContext]
    omega

def batchRaw {width : Nat} (limit : Word width) (template : Frame width) (remaining : Word width)
    (state : State width) (scratch : Packet width) (stack : StackState width) : StackState width × WordHashInteriorControl.Outcome width :=
  if hz : remaining.val=0 then (stack,⟨state,true⟩) else
    if state.oldCount.val=0 then (stack,⟨state,true⟩) else
      let stepped:=transferRaw limit template state scratch stack
      let tail:=batchRaw limit template (word width (remaining.val-1)) stepped.2.state scratch stepped.1
      (tail.1,⟨tail.2.state,true⟩)
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)];omega

def batchProfile {width : Nat} (limit : Word width) (template : Frame width) (remaining : Word width)
    (state : State width) (scratch : Packet width) (stack : StackState width) : (StackState width × WordHashInteriorControl.Outcome width) × Nat :=
  if hz : remaining.val=0 then ((stack,⟨state,true⟩),4) else
    if state.oldCount.val=0 then ((stack,⟨state,true⟩),8) else
      let stepped:=transferProfile limit template state scratch stack
      let tail:=batchProfile limit template (word width (remaining.val-1)) stepped.1.2.state scratch stepped.1.1
      ((tail.1.1,⟨tail.1.2.state,true⟩),8+stepped.2+5+2+tail.2+1)
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)];omega

theorem batch_erasure {width : Nat} (limit : Word width) (template : Frame width) (remaining : Word width)
    (state : State width) (scratch : Packet width) (stack : StackState width) :
    batchRaw limit template remaining state scratch stack=(batchProfile limit template remaining state scratch stack).1 := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state stack with
  | ind n ih =>
    subst n
    rw [batchRaw,batchProfile]
    by_cases hz : remaining.val=0
    · simp only [hz,dite_true]
    · simp only [hz,dite_false,←transfer_erasure]
      by_cases ho : state.oldCount.val=0
      · simp only [ho,ite_true]
      · simp only [ho,ite_false]
        have hd : (word width (remaining.val-1)).val<remaining.val := by
          rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
        rw [ih _ hd _ _ _ rfl]

theorem batch_result {width : Nat} (limit : Word width) (template : Frame width) (remaining : Word width)
    (state : State width) (scratch : Packet width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (batchRaw limit template remaining state scratch stack).2=WordHashInteriorControl.batch limit template remaining state scratch := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state stack with
  | ind n ih =>
    subst n
    rw [batchRaw,WordHashInteriorControl.batch]
    by_cases hz : remaining.val=0
    · simp only [hz,dite_true]
    · simp only [hz,dite_false]
      by_cases ho : state.oldCount.val=0
      · simp only [ho,ite_true]
      · simp only [ho,ite_false]
        have hd : (word width (remaining.val-1)).val<remaining.val := by
          rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
        rw [ih _ hd _ _ _ rfl,transfer_result limit template state scratch stack hw hb]

theorem batch_words {width : Nat} (limit : Word width) (template : Frame width) (remaining : Word width)
    (state : State width) (scratch : Packet width) (stack : StackState width) :
    (batchRaw limit template remaining state scratch stack).1.words=stack.words := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state stack with
  | ind n ih =>
    subst n
    rw [batchRaw]
    by_cases hz : remaining.val=0
    · simp only [hz,dite_true]
    · simp only [hz,dite_false]
      by_cases ho : state.oldCount.val=0
      · simp only [ho,ite_true]
      · simp only [ho,ite_false]
        have hd : (word width (remaining.val-1)).val<remaining.val := by
          rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
        rw [ih _ hd _ _ _ rfl,transfer_words]

theorem batch_work {width : Nat} (limit : Word width) (template : Frame width) (remaining : Word width)
    (state : State width) (scratch : Packet width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (batchProfile limit template remaining state scratch stack).2≤
      8192*(WordHashABIControl.batch (WordHashABIErase.program width) limit template remaining state scratch).work := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state stack with
  | ind n ih =>
    subst n
    rw [batchProfile,WordHashABIControl.batch]
    by_cases hz : remaining.val=0
    · simp only [hz,dite_true]
      decide
    · simp only [hz,dite_false,←transfer_erasure]
      by_cases ho : state.oldCount.val=0
      · simp only [ho,ite_true]
        decide
      · simp only [ho,ite_false]
        have hd : (word width (remaining.val-1)).val<remaining.val := by
          rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
        let stepped:=transferRaw limit template state scratch stack
        have ht:=transfer_work limit template state scratch stack hw hb
        have hr:=ih _ hd (word width (remaining.val-1)) stepped.2.state stepped.1 rfl
        have hs : stepped.2.state=(WordHashABIControl.transfer (WordHashABIErase.program width) limit template state scratch).state := by
          rw [show stepped.2=WordHashInteriorControl.transfer limit template state scratch from transfer_result limit template state scratch stack hw hb]
          exact congrArg WordHashInteriorControl.Outcome.state (WordHashInteriorControl.transfer_erasure limit template state scratch)
        rw [hs] at hr
        simp only [stepped] at hr
        rw [hs]
        omega

def scheduledPutRaw {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) (stack : StackState width) : StackState width × WordHashInteriorControl.Outcome width :=
  let edited:=dualRaw limit template state scratch key value stack
  if edited.2.accepted then
    let migrated:=batchRaw limit template (word width 4) edited.2.state scratch edited.1
    (migrated.1,⟨migrated.2.state,true⟩)
  else (edited.1,⟨edited.2.state,false⟩)

def scheduledPutProfile {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) (stack : StackState width) : (StackState width × WordHashInteriorControl.Outcome width) × Nat :=
  let edited:=dualProfile limit template state scratch key value stack
  if edited.1.2.accepted then
    let migrated:=batchProfile limit template (word width 4) edited.1.2.state scratch edited.1.1
    ((migrated.1.1,⟨migrated.1.2.state,true⟩),20+edited.2+migrated.2)
  else ((edited.1.1,⟨edited.1.2.state,false⟩),14+edited.2)

theorem scheduled_put_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) (stack : StackState width) :
    scheduledPutRaw limit template state scratch key value stack=(scheduledPutProfile limit template state scratch key value stack).1 := by
  simp only [scheduledPutRaw,scheduledPutProfile,←dual_erasure,←batch_erasure]
  split <;> rfl

theorem scheduled_put_result {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (scheduledPutRaw limit template state scratch key value stack).2=WordHashInteriorControl.scheduledPut limit template state scratch key value := by
  simp only [scheduledPutRaw,WordHashInteriorControl.scheduledPut,dual_result]
  split
  · rw [batch_result limit template _ _ scratch _ hw hb]
  · rfl

theorem scheduled_put_words {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) (stack : StackState width) :
    (scheduledPutRaw limit template state scratch key value stack).1.words=stack.words := by
  unfold scheduledPutRaw
  dsimp only
  split
  · rw [batch_words,dual_words]
  · rw [dual_words]

theorem scheduled_put_work {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key value : Word width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (scheduledPutProfile limit template state scratch key value stack).2≤
      8192*(WordHashABIControl.scheduledPut (WordHashABIErase.program width) limit template state scratch key value).work := by
  have he:=dual_work limit template state scratch key value stack
  have hm:=batch_work limit template (word width 4) (dualRaw limit template state scratch key value stack).2.state scratch
    (dualRaw limit template state scratch key value stack).1 hw hb
  simp only [dual_result,WordHashInteriorControl.dual_erasure,WordHashInteriorControl.projection] at hm
  unfold scheduledPutProfile WordHashABIControl.scheduledPut
  dsimp only
  simp only [←dual_erasure,dual_result,WordHashInteriorControl.dual_erasure,WordHashInteriorControl.projection]
  split <;> simp_all <;> omega

def scheduledEraseRaw {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) (stack : StackState width) : StackState width × WordHashInteriorControl.Outcome width :=
  let edited:=eraseBothRaw limit template state scratch key stack
  let migrated:=batchRaw limit template (word width 4) edited.2.state scratch edited.1
  (migrated.1,⟨migrated.2.state,true⟩)

def scheduledEraseProfile {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) (stack : StackState width) : (StackState width × WordHashInteriorControl.Outcome width) × Nat :=
  let edited:=eraseBothProfile limit template state scratch key stack
  let migrated:=batchProfile limit template (word width 4) edited.1.2.state scratch edited.1.1
  ((migrated.1.1,⟨migrated.1.2.state,true⟩),16+edited.2+migrated.2)

theorem scheduled_erase_erasure {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) (stack : StackState width) :
    scheduledEraseRaw limit template state scratch key stack=(scheduledEraseProfile limit template state scratch key stack).1 := by
  simp only [scheduledEraseRaw,scheduledEraseProfile,←erase_both_erasure,←batch_erasure]

theorem scheduled_erase_result {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (scheduledEraseRaw limit template state scratch key stack).2=WordHashInteriorControl.scheduledErase limit template state scratch key := by
  simp only [scheduledEraseRaw,WordHashInteriorControl.scheduledErase,erase_both_result]
  rw [batch_result limit template _ _ scratch _ hw hb]

theorem scheduled_erase_words {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) (stack : StackState width) :
    (scheduledEraseRaw limit template state scratch key stack).1.words=stack.words := by
  simp only [scheduledEraseRaw,batch_words,erase_both_words]

theorem scheduled_erase_work {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (scratch : Packet width) (key : Word width) (stack : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (scheduledEraseProfile limit template state scratch key stack).2≤
      8192*(WordHashABIControl.scheduledErase (WordHashABIErase.program width) limit template state scratch key).work := by
  have he:=erase_both_work limit template state scratch key stack
  have hm:=batch_work limit template (word width 4) (eraseBothRaw limit template state scratch key stack).2.state scratch
    (eraseBothRaw limit template state scratch key stack).1 hw hb
  simp only [erase_both_result,WordHashInteriorControl.erase_both_erasure,WordHashInteriorControl.projection] at hm
  unfold scheduledEraseProfile WordHashABIControl.scheduledErase
  dsimp only
  simp only [←erase_both_erasure,erase_both_result,WordHashInteriorControl.erase_both_erasure,WordHashInteriorControl.projection]
  omega

end DynamicLexBFS.WordHashInteriorControlCost
