module
public import WordHashInteriorBankCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorEraseCost
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)

def result {width : Nat} (state : StackState width) : WordHashHeapPut.State width :=
  WordHashWordInsert.result (WordHashInteriorBankCost.returnedMachine state)

-- Each destructive erase callback executes counter refresh before the bank
-- call, using the frame actually returned by that refresh. Caller words are
-- threaded through both procedures, including arbitrary nonempty prefixes.

def unlinkRaw {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (state : StackState width) : StackState width :=
  let current:=WordHashInteriorBankCost.refreshRaw frame destination bank scratch state
  WordHashInteriorBankCost.unlinkRaw limit (WordHashFlatABI.view current.store).frame destination bank.memory scratch key current

def unlinkProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (state : StackState width) : StackState width × Nat :=
  let current:=WordHashInteriorBankCost.refreshProfile frame destination bank scratch state
  let out:=WordHashInteriorBankCost.unlinkProfile limit (WordHashFlatABI.view current.1.store).frame destination bank.memory scratch key current.1
  (out.1,current.2+out.2+1)

theorem unlink_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (state : StackState width) :
    unlinkRaw limit frame destination bank scratch key state=(unlinkProfile limit frame destination bank scratch key state).1 := by
  simp only [unlinkRaw,unlinkProfile,←WordHashInteriorBankCost.refresh_erasure,←WordHashInteriorBankCost.unlink_erasure]

theorem unlink_result {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (state : StackState width) :
    result (unlinkRaw limit frame destination bank scratch key state)=WordHashInteriorErase.unlink limit frame destination bank scratch key := by
  unfold result unlinkRaw
  rw [WordHashInteriorBankCost.unlink_result,WordHashInteriorBankCost.refresh_frame]
  rfl

theorem unlink_words {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (state : StackState width) :
    (unlinkRaw limit frame destination bank scratch key state).words=state.words := by
  rw [unlinkRaw,WordHashInteriorBankCost.unlink_words,WordHashInteriorBankCost.refresh_words]

theorem unlink_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (state : StackState width) :
    (unlinkProfile limit frame destination bank scratch key state).2≤4096*(WordHashABIErase.unlink limit frame destination bank scratch key).work := by
  have hr:=WordHashInteriorBankCost.refresh_charge frame destination bank scratch state
  have hb:=WordHashInteriorBankCost.unlink_work limit (WordHashInteriorBank.refresh frame destination bank scratch) destination bank.memory scratch key
    (WordHashInteriorBankCost.refreshRaw frame destination bank scratch state)
  unfold unlinkProfile WordHashABIErase.unlink WordHashABIErase.withCounters
  dsimp only
  simp only [←WordHashInteriorBankCost.refresh_erasure,WordHashInteriorBankCost.refresh_frame]
  rw [WordHashInteriorBank.refresh_erasure] at hb
  rw [WordHashInteriorBank.refresh_erasure,
    (WordHashABIBank.refresh_refinement frame destination bank scratch).2]
  omega

def plantRaw {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) (state : StackState width) : StackState width :=
  let current:=WordHashInteriorBankCost.refreshRaw frame destination bank scratch state
  WordHashInteriorBankCost.plantRaw limit (WordHashFlatABI.view current.store).frame destination bank.memory scratch location key value current

def plantProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) (state : StackState width) : StackState width × Nat :=
  let current:=WordHashInteriorBankCost.refreshProfile frame destination bank scratch state
  let out:=WordHashInteriorBankCost.plantProfile limit (WordHashFlatABI.view current.1.store).frame destination bank.memory scratch location key value current.1
  (out.1,current.2+out.2+1)

theorem plant_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) (state : StackState width) :
    plantRaw limit frame destination bank scratch location key value state=(plantProfile limit frame destination bank scratch location key value state).1 := by
  simp only [plantRaw,plantProfile,←WordHashInteriorBankCost.refresh_erasure,←WordHashInteriorBankCost.plant_erasure]

theorem plant_result {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) (state : StackState width) :
    result (plantRaw limit frame destination bank scratch location key value state)=WordHashInteriorErase.plant limit frame destination bank scratch location key value := by
  unfold result plantRaw
  rw [WordHashInteriorBankCost.plant_result,WordHashInteriorBankCost.refresh_frame]
  rfl

theorem plant_words {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) (state : StackState width) :
    (plantRaw limit frame destination bank scratch location key value state).words=state.words := by
  rw [plantRaw,WordHashInteriorBankCost.plant_words,WordHashInteriorBankCost.refresh_words]

theorem plant_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) (state : StackState width) :
    (plantProfile limit frame destination bank scratch location key value state).2≤4096*(WordHashABIErase.plant limit frame destination bank scratch location key value).work := by
  have hr:=WordHashInteriorBankCost.refresh_charge frame destination bank scratch state
  have hb:=WordHashInteriorBankCost.plant_work limit (WordHashInteriorBank.refresh frame destination bank scratch) destination bank.memory scratch location key value
    (WordHashInteriorBankCost.refreshRaw frame destination bank scratch state)
  unfold plantProfile WordHashABIErase.plant WordHashABIErase.withCounters
  dsimp only
  simp only [←WordHashInteriorBankCost.refresh_erasure,WordHashInteriorBankCost.refresh_frame]
  rw [WordHashInteriorBank.refresh_erasure] at hb
  rw [WordHashInteriorBank.refresh_erasure,
    (WordHashABIBank.refresh_refinement frame destination bank scratch).2]
  omega

def closeRaw {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width)  (state : StackState width) : StackState width :=
  let current:=WordHashInteriorBankCost.refreshRaw frame destination bank scratch state
  WordHashInteriorBankCost.closeRaw limit (WordHashFlatABI.view current.store).frame destination bank.memory scratch  current

def closeProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width)  (state : StackState width) : StackState width × Nat :=
  let current:=WordHashInteriorBankCost.refreshProfile frame destination bank scratch state
  let out:=WordHashInteriorBankCost.closeProfile limit (WordHashFlatABI.view current.1.store).frame destination bank.memory scratch  current.1
  (out.1,current.2+out.2+1)

theorem close_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width)  (state : StackState width) :
    closeRaw limit frame destination bank scratch  state=(closeProfile limit frame destination bank scratch  state).1 := by
  simp only [closeRaw,closeProfile,←WordHashInteriorBankCost.refresh_erasure,←WordHashInteriorBankCost.close_erasure]

theorem close_result {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width)  (state : StackState width) :
    result (closeRaw limit frame destination bank scratch  state)=WordHashInteriorErase.close limit frame destination bank scratch  := by
  unfold result closeRaw
  rw [WordHashInteriorBankCost.close_result,WordHashInteriorBankCost.refresh_frame]
  rfl

theorem close_words {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width)  (state : StackState width) :
    (closeRaw limit frame destination bank scratch  state).words=state.words := by
  rw [closeRaw,WordHashInteriorBankCost.close_words,WordHashInteriorBankCost.refresh_words]

theorem close_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width)  (state : StackState width) :
    (closeProfile limit frame destination bank scratch  state).2≤4096*(WordHashABIErase.close limit frame destination bank scratch ).work := by
  have hr:=WordHashInteriorBankCost.refresh_charge frame destination bank scratch state
  have hb:=WordHashInteriorBankCost.close_work limit (WordHashInteriorBank.refresh frame destination bank scratch) destination bank.memory scratch
    (WordHashInteriorBankCost.refreshRaw frame destination bank scratch state)
  unfold closeProfile WordHashABIErase.close WordHashABIErase.withCounters
  dsimp only
  simp only [←WordHashInteriorBankCost.refresh_erasure,WordHashInteriorBankCost.refresh_frame]
  rw [WordHashInteriorBank.refresh_erasure] at hb
  rw [WordHashInteriorBank.refresh_erasure,
    (WordHashABIBank.refresh_refinement frame destination bank scratch).2]
  omega

-- The location is computed before the tail load overwrites packet.cursor.
-- Its evaluator reads the CURRENT store and writes the explicit auxiliary
-- cursor register. No old heap is retained to recover this word later.
def locationExpr : WordHashWordProgram.Expr := .subtract (.register .cursor) (.literal 1)

def locationRaw {width : Nat} (state : StackState width) : StackState width :=
  {state with cursor:=WordHashInteriorStore.evaluate locationExpr state.store}

def locationProfile {width : Nat} (state : StackState width) : StackState width × Nat :=
  (locationRaw state,(WordHashMachineABI.evaluate (WordHashFlatABI.view state.store)
    (WordHashInteriorLanguage.expression locationExpr)).2+1)

theorem location_erasure {width : Nat} (state : StackState width) : locationRaw state=(locationProfile state).1 := rfl

theorem location_work {width : Nat} (state : StackState width) : (locationProfile state).2=5 := rfl

def originalCode : List WordHashInteriorUnlinkCost.Instruction :=
  [.write (.argument .live) (.register (.packet false .value))]

def searchedRaw {width : Nat} (state : StackState width) : StackState width :=
  WordHashInteriorKernelCost.queryRaw (WordHashInteriorUnlinkCost.run originalCode state)

theorem searched_store {width : Nat} (state : StackState width) :
    (searchedRaw state).store=WordHashInteriorErase.queried state.store := rfl

def loadedRaw {width : Nat} (state : StackState width) : StackState width :=
  WordHashInteriorUnlinkCost.execute (.wordCode WordHashInteriorErase.tailCode) (locationRaw state)

theorem loaded_store {width : Nat} (state : StackState width) :
    (loadedRaw state).store=WordHashInteriorErase.tail state.store := rfl

theorem loaded_location {width : Nat} (state : StackState width) :
    (loadedRaw state).cursor=WordHashInteriorStore.evaluate locationExpr state.store := rfl

def saveCode : List WordHashInteriorUnlinkCost.Instruction :=
  [.push (.register (.packet false .value)),.push (.register (.packet false .key)),
    .push (.register (.argument .live)),.push .cursor]

def payload {width : Nat} (state : StackState width) : WordHashInteriorUnlink.Saved width :=
  ⟨state.cursor,state.store.registers (.argument .live),state.store.registers (.packet false .key),state.store.registers (.packet false .value)⟩

theorem save_output {width : Nat} (state : StackState width) :
    WordHashInteriorUnlinkCost.run saveCode state={state with words:=WordHashInteriorUnlinkCost.encodeSaved (payload state)++state.words} := rfl

theorem save_work {width : Nat} (state : StackState width) :
    (WordHashInteriorUnlinkCost.charged saveCode state).2=17 := rfl

theorem loaded_payload {width : Nat} (state : StackState width) :
    payload (loadedRaw (searchedRaw state))=
      ⟨WordHashInteriorStore.evaluate locationExpr (WordHashInteriorErase.queried state.store),
        (WordHashInteriorStore.machine state.store).packet.value,
        (WordHashInteriorErase.tail (WordHashInteriorErase.queried state.store)).registers (.packet false .key),
        (WordHashInteriorErase.tail (WordHashInteriorErase.queried state.store)).registers (.packet false .value)⟩ := by
  unfold payload
  rw [loaded_location,loaded_store,searched_store,WordHashInteriorErase.tail_original_key]

def resaveCode : List WordHashInteriorUnlinkCost.Instruction :=
  [.push (.saved .value),.push (.saved .key),.push (.saved .next),.push (.saved .address)]

theorem resave_output {width : Nat} (state : StackState width) :
    WordHashInteriorUnlinkCost.run resaveCode state={state with words:=WordHashInteriorUnlinkCost.encodeSaved state.saved++state.words} := rfl

theorem resave_work {width : Nat} (state : StackState width) :
    (WordHashInteriorUnlinkCost.charged resaveCode state).2=17 := rfl

-- This wrapper executes the stack program, the destructive unlink, then pops
-- the frame from the RETURNED stack. It does not restore an old Store or heap.
def protectedRaw {width : Nat} (code : List WordHashInteriorUnlinkCost.Instruction)
    (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (state : StackState width) : StackState width :=
  let pushed:=WordHashInteriorUnlinkCost.run code state
  let out:=unlinkRaw limit frame destination bank scratch key pushed
  WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.popCode out

def protectedProfile {width : Nat} (code : List WordHashInteriorUnlinkCost.Instruction)
    (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (state : StackState width) : StackState width × Nat :=
  let pushed:=WordHashInteriorUnlinkCost.charged code state
  let out:=unlinkProfile limit frame destination bank scratch key pushed.1
  let back:=WordHashInteriorUnlinkCost.charged WordHashInteriorUnlinkCost.popCode out.1
  (back.1,pushed.2+out.2+back.2+3)

theorem protected_erasure {width : Nat} (code : List WordHashInteriorUnlinkCost.Instruction)
    (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (state : StackState width) :
    protectedRaw code limit frame destination bank scratch key state=(protectedProfile code limit frame destination bank scratch key state).1 := by
  simp only [protectedRaw,protectedProfile,←WordHashInteriorUnlinkCost.run_erasure,←unlink_erasure]

theorem protected_output {width : Nat} (code : List WordHashInteriorUnlinkCost.Instruction)
    (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (state : StackState width)
    (saved : WordHashInteriorUnlink.Saved width)
    (hp : (WordHashInteriorUnlinkCost.run code state).words=WordHashInteriorUnlinkCost.encodeSaved saved++state.words) :
    let out:=protectedRaw code limit frame destination bank scratch key state
    out.saved=saved ∧ out.words=state.words ∧ result out=WordHashInteriorErase.unlink limit frame destination bank scratch key := by
  have hw:=unlink_words limit frame destination bank scratch key (WordHashInteriorUnlinkCost.run code state)
  have hpop:=WordHashInteriorUnlinkCost.pop_output
    (unlinkRaw limit frame destination bank scratch key (WordHashInteriorUnlinkCost.run code state)) saved state.words (hw.trans hp)
  dsimp only
  rw [protectedRaw,hpop]
  exact ⟨rfl,rfl,unlink_result limit frame destination bank scratch key (WordHashInteriorUnlinkCost.run code state)⟩

theorem protected_work {width : Nat} (code : List WordHashInteriorUnlinkCost.Instruction)
    (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (state : StackState width)
    (saved : WordHashInteriorUnlink.Saved width)
    (hp : (WordHashInteriorUnlinkCost.run code state).words=WordHashInteriorUnlinkCost.encodeSaved saved++state.words)
    (hc : (WordHashInteriorUnlinkCost.charged code state).2=17) :
    (protectedProfile code limit frame destination bank scratch key state).2≤
      4096*(WordHashABIErase.unlink limit frame destination bank scratch key).work+45 := by
  have hw:=unlink_work limit frame destination bank scratch key (WordHashInteriorUnlinkCost.run code state)
  have hs:=unlink_words limit frame destination bank scratch key (WordHashInteriorUnlinkCost.run code state)
  have hpop:=WordHashInteriorUnlinkCost.pop_work
    (unlinkRaw limit frame destination bank scratch key (WordHashInteriorUnlinkCost.run code state)) saved state.words (hs.trans hp)
  unfold protectedProfile
  dsimp only
  simp only [←WordHashInteriorUnlinkCost.run_erasure,←unlink_erasure]
  rw [hpop]
  omega

-- Last-slot and compacting branches use identical real first unlink calls.
-- In the compacting branch the popped words are pushed again before the
-- second unlink can clobber the auxiliary saved-word registers.
def foundRaw {width : Nat} (last : Bool) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (state : StackState width) : StackState width :=
  let first:=protectedRaw saveCode limit frame destination bank scratch (state.store.registers (.argument .live)) state
  if last then closeRaw limit frame destination (result first) scratch first else
    let second:=protectedRaw resaveCode limit frame destination (result first) scratch first.saved.key first
    let planted:=plantRaw limit frame destination (result second) scratch second.saved.address second.saved.key second.saved.value second
    closeRaw limit frame destination (result planted) scratch planted

def foundProfile {width : Nat} (last : Bool) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (state : StackState width) : StackState width × Nat :=
  let first:=protectedProfile saveCode limit frame destination bank scratch (state.store.registers (.argument .live)) state
  if last then
    let closed:=closeProfile limit frame destination (result first.1) scratch first.1
    (closed.1,first.2+closed.2+2)
  else
    let second:=protectedProfile resaveCode limit frame destination (result first.1) scratch first.1.saved.key first.1
    let planted:=plantProfile limit frame destination (result second.1) scratch second.1.saved.address second.1.saved.key second.1.saved.value second.1
    let closed:=closeProfile limit frame destination (result planted.1) scratch planted.1
    (closed.1,first.2+second.2+planted.2+closed.2+7)

theorem found_erasure {width : Nat} (last : Bool) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (state : StackState width) :
    foundRaw last limit frame destination bank scratch state=(foundProfile last limit frame destination bank scratch state).1 := by
  simp only [foundRaw,foundProfile,←protected_erasure,←close_erasure,←plant_erasure]
  split <;> rfl

theorem found_output {width : Nat} (last : Bool) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (state : StackState width) :
    let saved:=payload state
    let first:=WordHashInteriorErase.unlink limit frame destination bank scratch saved.next
    result (foundRaw last limit frame destination bank scratch state)=
      if last then WordHashInteriorErase.close limit frame destination first scratch else
        WordHashInteriorErase.close limit frame destination
          (WordHashInteriorErase.plant limit frame destination
            (WordHashInteriorErase.unlink limit frame destination first scratch saved.key) scratch saved.address saved.key saved.value) scratch := by
  have h1:=protected_output saveCode limit frame destination bank scratch (state.store.registers (.argument .live)) state (payload state)
    (congrArg StackState.words (save_output state))
  let first:=protectedRaw saveCode limit frame destination bank scratch (state.store.registers (.argument .live)) state
  have h2:=protected_output resaveCode limit frame destination (result first) scratch first.saved.key first first.saved
    (congrArg StackState.words (resave_output first))
  dsimp only
  unfold foundRaw
  split
  · rw [close_result,h1.2.2];rfl
  · rw [close_result,plant_result,h2.2.2,h2.1,h1.1,h1.2.2];rfl

theorem found_words {width : Nat} (last : Bool) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (state : StackState width) :
    (foundRaw last limit frame destination bank scratch state).words=state.words := by
  have h1:=protected_output saveCode limit frame destination bank scratch (state.store.registers (.argument .live)) state (payload state)
    (congrArg StackState.words (save_output state))
  let first:=protectedRaw saveCode limit frame destination bank scratch (state.store.registers (.argument .live)) state
  have h2:=protected_output resaveCode limit frame destination (result first) scratch first.saved.key first first.saved
    (congrArg StackState.words (resave_output first))
  unfold foundRaw
  split
  · rw [close_words,h1.2.1]
  · rw [close_words,plant_words,h2.2.1,h1.2.1]

def searchedProfile {width : Nat} (state : StackState width) : StackState width × Nat :=
  let copied:=WordHashInteriorUnlinkCost.charged originalCode state
  let out:=WordHashInteriorKernelCost.queryProfile copied.1
  (out.1,copied.2+out.2+1)

theorem searched_erasure {width : Nat} (state : StackState width) : searchedRaw state=(searchedProfile state).1 := by
  simp only [searchedRaw,searchedProfile,←WordHashInteriorUnlinkCost.run_erasure,←WordHashInteriorKernelCost.query_profile_erasure]

def loadedProfile {width : Nat} (state : StackState width) : StackState width × Nat :=
  let located:=locationProfile state
  let code:=WordHashInteriorErase.tailCode
  (WordHashInteriorUnlinkCost.execute (.wordCode code) located.1,
    located.2+WordHashInteriorUnlinkCost.instructionWork (.wordCode code) located.1+1)

theorem loaded_erasure {width : Nat} (state : StackState width) : loadedRaw state=(loadedProfile state).1 := rfl

def currentBank {width : Nat} (state : StackState width) : WordHashHeapPut.State width :=
  ⟨state.store.heap,(WordHashInteriorStore.context state.store).initialized,(WordHashInteriorStore.context state.store).live⟩

theorem searched_bank {width : Nat} (state : StackState width) : currentBank (searchedRaw state)=currentBank state := by
  unfold currentBank
  rw [searched_store,WordHashInteriorErase.queried_context]
  have hh : (WordHashInteriorErase.queried state.store).heap=state.store.heap := by
    rw [WordHashInteriorErase.queried,WordHashInteriorLookup.query_heap]
    rfl
  rw [hh]

theorem loaded_bank {width : Nat} (state : StackState width) : currentBank (loadedRaw state)=currentBank state := by
  have hr : WordHashInteriorLookup.readOnly WordHashInteriorErase.tailCode := by decide
  have hh:=WordHashInteriorLookup.run_read_only_heap WordHashInteriorErase.tailCode state.store hr
  unfold currentBank
  rw [loaded_store,WordHashInteriorErase.tail_context]
  exact congrArg (fun heap=> (⟨heap,(WordHashInteriorStore.context state.store).initialized,
    (WordHashInteriorStore.context state.store).live⟩ : WordHashHeapPut.State width)) hh

theorem searched_words {width : Nat} (state : StackState width) : (searchedRaw state).words=state.words := rfl

theorem loaded_words {width : Nat} (state : StackState width) : (loadedRaw state).words=state.words := rfl

def lastSlotExpr : WordHashWordProgram.Expr := .subtract (.metadata .live) (.literal 1)

def isLast {width : Nat} (state : StackState width) : Bool :=
  decide (state.cursor.val=(WordHashInteriorStore.evaluate lastSlotExpr state.store).val)

-- Outcome pairs here expose the returned bank as an observation. Physical
-- register/RAM ownership of caller parameters and results remains separate.
def insideRaw {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : StackState width) : StackState width × WordHashHeapPut.State width :=
  let searched:=searchedRaw state
  if WordHashInteriorStore.test WordHashWordErase.missing searched.store then (searched,currentBank searched) else
    let loaded:=loadedRaw searched
    if WordHashInteriorStore.test WordHashWordErase.loadMissing loaded.store then (loaded,currentBank loaded) else
      let out:=foundRaw (isLast loaded) limit frame destination (currentBank loaded) scratch loaded
      (out,result out)

def guardWork (condition : WordHashWordProgram.Test) : Nat := WordHashWordProgram.testWork condition+1

def insideProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : StackState width) : (StackState width × WordHashHeapPut.State width) × Nat :=
  let searched:=searchedProfile state
  let common:=searched.2+guardWork WordHashWordErase.missing+4
  if WordHashInteriorStore.test WordHashWordErase.missing searched.1.store then ((searched.1,currentBank searched.1),common) else
    let loaded:=loadedProfile searched.1
    let tailCharge:=common+loaded.2+guardWork WordHashWordErase.loadMissing+1
    if WordHashInteriorStore.test WordHashWordErase.loadMissing loaded.1.store then ((loaded.1,currentBank loaded.1),tailCharge) else
      let out:=foundProfile (isLast loaded.1) limit frame destination (currentBank loaded.1) scratch loaded.1
      let selected:=WordHashWordProgram.expressionWork lastSlotExpr+3
      ((out.1,result out.1),tailCharge+selected+out.2+1)

theorem inside_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : StackState width) : insideRaw limit frame destination scratch state=(insideProfile limit frame destination scratch state).1 := by
  simp only [insideRaw,insideProfile,←searched_erasure,←loaded_erasure,←found_erasure]
  split
  · rfl
  · split <;> rfl

theorem inside_words {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : StackState width) : (insideRaw limit frame destination scratch state).1.words=state.words := by
  unfold insideRaw
  dsimp only
  split
  · exact searched_words state
  · split
    · rw [loaded_words,searched_words]
    · rw [found_words,loaded_words,searched_words]

theorem inside_result {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : StackState width) : (insideRaw limit frame destination scratch state).2=WordHashInteriorErase.inside limit frame destination scratch state.store := by
  simp only [insideRaw,WordHashInteriorErase.inside,searched_store,loaded_store,loaded_bank,searched_bank]
  split
  · rfl
  · split
    · rfl
    · rw [found_output,loaded_payload]
      simp only [isLast,loaded_location,loaded_store,searched_store,locationExpr,lastSlotExpr,currentBank]
      by_cases hl : (WordHashInteriorStore.evaluate locationExpr (WordHashInteriorErase.queried state.store)).val=
          (WordHashInteriorStore.evaluate lastSlotExpr (WordHashInteriorErase.tail (WordHashInteriorErase.queried state.store))).val
      all_goals simp_all [locationExpr,lastSlotExpr,WordHashInteriorErase.tail_original_key]

def eraseRaw {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (state : StackState width) : StackState width × WordHashHeapPut.State width :=
  let ready:=WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch (WordHashControlFrames.live frame destination) key (word width 0) .value state
  insideRaw limit frame destination scratch ready

def eraseProfile {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (state : StackState width) : (StackState width × WordHashHeapPut.State width) × Nat :=
  let ready:=WordHashInteriorBankCost.hashedProfile limit frame destination heap scratch (WordHashControlFrames.live frame destination) key (word width 0) .value state
  let out:=insideProfile limit frame destination scratch ready.1
  (out.1,ready.2+out.2+1)

theorem erase_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (state : StackState width) :
    eraseRaw limit frame destination heap scratch key state=(eraseProfile limit frame destination heap scratch key state).1 := by
  simp only [eraseRaw,eraseProfile,←WordHashInteriorBankCost.hashed_erasure,←inside_erasure]

theorem erase_result {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (state : StackState width) :
    (eraseRaw limit frame destination heap scratch key state).2=WordHashInteriorErase.erase limit frame destination heap scratch key := by
  rw [eraseRaw,inside_result,WordHashInteriorBankCost.hashed_store]
  rfl

theorem erase_words {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (state : StackState width) :
    (eraseRaw limit frame destination heap scratch key state).1.words=state.words := by
  rw [eraseRaw,inside_words,WordHashInteriorBankCost.hashed_words]

def branchWork {width : Nat} (last : Bool) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (saved : WordHashInteriorUnlink.Saved width) : Nat :=
  let first:=WordHashABIErase.unlink limit frame destination bank scratch saved.next
  if last then first.work+(WordHashABIErase.close limit frame destination first.bank scratch).work else
    let second:=WordHashABIErase.unlink limit frame destination first.bank scratch saved.key
    let planted:=WordHashABIErase.plant limit frame destination second.bank scratch saved.address saved.key saved.value
    first.work+second.work+planted.work+(WordHashABIErase.close limit frame destination planted.bank scratch).work

theorem found_work {width : Nat} (last : Bool) (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (state : StackState width) :
    (foundProfile last limit frame destination bank scratch state).2≤
      4096*branchWork last limit frame destination bank scratch (payload state)+100 := by
  let first:=protectedRaw saveCode limit frame destination bank scratch (payload state).next state
  let second:=protectedRaw resaveCode limit frame destination (result first) scratch first.saved.key first
  let planted:=plantRaw limit frame destination (result second) scratch second.saved.address second.saved.key second.saved.value second
  have h1:=protected_output saveCode limit frame destination bank scratch (payload state).next state (payload state)
    (congrArg StackState.words (save_output state))
  have h2:=protected_output resaveCode limit frame destination (result first) scratch first.saved.key first first.saved
    (congrArg StackState.words (resave_output first))
  have w1:=protected_work saveCode limit frame destination bank scratch (payload state).next state (payload state)
    (congrArg StackState.words (save_output state)) (save_work state)
  have w2:=protected_work resaveCode limit frame destination (result first) scratch first.saved.key first first.saved
    (congrArg StackState.words (resave_output first)) (resave_work first)
  have wp:=plant_work limit frame destination (result second) scratch second.saved.address second.saved.key second.saved.value second
  have wc1:=close_work limit frame destination (result first) scratch first
  have wc2:=close_work limit frame destination (result planted) scratch planted
  have p1 : result first=(WordHashABIErase.unlink limit frame destination bank scratch (payload state).next).bank :=
    h1.2.2.trans (WordHashInteriorErase.unlink_erasure limit frame destination bank scratch (payload state).next)
  have p2 : result second=(WordHashABIErase.unlink limit frame destination
      (WordHashABIErase.unlink limit frame destination bank scratch (payload state).next).bank scratch (payload state).key).bank := by
    rw [show result second=WordHashInteriorErase.unlink limit frame destination (result first) scratch first.saved.key from h2.2.2,
      WordHashInteriorErase.unlink_erasure,p1,show first.saved=payload state from h1.1]
  have s2 : second.saved=payload state := h2.1.trans h1.1
  have pp : result planted=(WordHashABIErase.plant limit frame destination
      (WordHashABIErase.unlink limit frame destination
        (WordHashABIErase.unlink limit frame destination bank scratch (payload state).next).bank scratch (payload state).key).bank
      scratch (payload state).address (payload state).key (payload state).value).bank := by
    rw [show result planted=WordHashInteriorErase.plant limit frame destination (result second) scratch second.saved.address second.saved.key second.saved.value from
      plant_result limit frame destination (result second) scratch second.saved.address second.saved.key second.saved.value second,
      WordHashInteriorErase.plant_erasure,p2,s2]
  rw [p1,show first.saved=payload state from h1.1] at w2
  rw [p2,s2] at wp
  rw [p1] at wc1
  rw [pp] at wc2
  unfold foundProfile branchWork
  dsimp only
  simp only [←protected_erasure,←plant_erasure]
  split
  · change (protectedProfile saveCode limit frame destination bank scratch (payload state).next state).2+
        (closeProfile limit frame destination (result first) scratch first).2+2≤_
    rw [p1]
    omega
  · change (protectedProfile saveCode limit frame destination bank scratch (payload state).next state).2+
        (protectedProfile resaveCode limit frame destination (result first) scratch first.saved.key first).2+
        (plantProfile limit frame destination (result second) scratch second.saved.address second.saved.key second.saved.value second).2+
        (closeProfile limit frame destination (result planted) scratch planted).2+7≤_
    rw [pp,p2,s2,p1,show first.saved=payload state from h1.1]
    omega

theorem searched_work {width : Nat} (state : StackState width) :
    (searchedProfile state).2=(WordHashWordQueryProgram.execute (WordHashInteriorStore.context state.store) (WordHashInteriorStore.machine state.store)).work+5 := by
  have h:=WordHashInteriorKernelCost.query_work (WordHashInteriorUnlinkCost.run originalCode state)
  have hc : (WordHashInteriorUnlinkCost.charged originalCode state).2=4 := rfl
  have hi : (WordHashInteriorUnlinkCost.run originalCode state).store=
      WordHashFlatCaller.write state.store (.argument .live) (state.store.registers (.packet false .value)) := rfl
  rw [hi,WordHashInteriorStore.context_write_argument,WordHashInteriorStore.machine_write_argument] at h
  unfold searchedProfile
  dsimp only
  simp only [←WordHashInteriorUnlinkCost.run_erasure]
  omega

def tailWork {width : Nat} (state : StackState width) : Nat :=
  (WordHashWordProgram.run (WordHashInteriorStore.context state.store) WordHashWordRecordLoad.loadCode
    {(WordHashInteriorStore.machine state.store) with packet:={(WordHashInteriorStore.machine state.store).packet with cursor:=(WordHashInteriorStore.context state.store).live}}).2

theorem loaded_work {width : Nat} (state : StackState width) : (loadedProfile state).2=tailWork state+9 := by
  change (locationProfile state).2+(WordHashInteriorStore.charged WordHashInteriorErase.tailCode state.store).2+1=_
  rw [location_work,WordHashInteriorStore.exact_work]
  change 5+(2+tailWork state+1)+1=tailWork state+9
  omega

-- Exact reference cost decomposition, with the real bank outcomes at each
-- call, rather than a count assumption derived from final-state equality.
def legacyWork {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : StackState width) : Nat :=
  let searched:=searchedRaw state
  let common:=(WordHashWordQueryProgram.execute (WordHashInteriorStore.context state.store) (WordHashInteriorStore.machine state.store)).work+
    2+WordHashWordProgram.testWork WordHashWordErase.missing+1
  if WordHashInteriorStore.test WordHashWordErase.missing searched.store then common+4 else
    let loaded:=loadedRaw searched
    let tailBase:=common+2+2+tailWork searched+WordHashWordProgram.testWork WordHashWordErase.loadMissing+1
    if WordHashInteriorStore.test WordHashWordErase.loadMissing loaded.store then tailBase+4 else
      let foundBase:=tailBase+WordHashWordProgram.expressionWork locationExpr+WordHashWordProgram.expressionWork lastSlotExpr+4+8
      foundBase+branchWork (isLast loaded) limit frame destination (currentBank loaded) scratch (payload loaded)+(if isLast loaded then 8 else 12)

theorem legacy_work_eq {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : StackState width) : legacyWork limit frame destination scratch state=
      (WordHashABIErase.inside limit frame destination scratch (WordHashInteriorStore.context state.store) (WordHashInteriorStore.machine state.store)).1.work := by
  have hmem : (WordHashInteriorStore.machine state.store).memory=state.store.heap := rfl
  let ctx:=WordHashInteriorStore.context state.store
  let q:=WordHashWordQueryProgram.execute ctx (WordHashInteriorStore.machine state.store)
  let l:=WordHashWordProgram.run ctx WordHashWordRecordLoad.loadCode
    {q.machine with packet:={q.machine.packet with cursor:=ctx.live}}
  have hq : WordHashInteriorStore.machine (WordHashInteriorErase.queried state.store)=q.machine := by
    rw [WordHashInteriorErase.queried_machine,WordHashErasedKernels.query_erasure]
  have hc : WordHashInteriorStore.context (WordHashInteriorErase.queried state.store)=ctx := WordHashInteriorErase.queried_context state.store
  have hl : WordHashInteriorStore.machine (WordHashInteriorErase.tail (WordHashInteriorErase.queried state.store))=l.1 := by
    rw [WordHashInteriorErase.tail_machine,hq,hc,WordHashErasedWordProgram.run_erasure]
  have hlc : WordHashInteriorStore.context (WordHashInteriorErase.tail (WordHashInteriorErase.queried state.store))=ctx :=
    (WordHashInteriorErase.tail_context _).trans hc
  have hm : WordHashInteriorStore.test WordHashWordErase.missing (WordHashInteriorErase.queried state.store)=
      (WordHashWordProgram.test ctx q.machine WordHashWordErase.missing).1 := by
    rw [WordHashInteriorStore.test_refinement,hq,hc,WordHashErasedWordProgram.test_erasure]
  have ht : WordHashInteriorStore.test WordHashWordErase.loadMissing (WordHashInteriorErase.tail (WordHashInteriorErase.queried state.store))=
      (WordHashWordProgram.test ctx l.1 WordHashWordErase.loadMissing).1 := by
    rw [WordHashInteriorStore.test_refinement,hl,hlc,WordHashErasedWordProgram.test_erasure]
  have htw : tailWork (searchedRaw state)=l.2 := by
    unfold tailWork
    rw [searched_store,hq,hc]
  have hloc : WordHashInteriorStore.evaluate locationExpr (WordHashInteriorErase.queried state.store)=
      (WordHashWordProgram.evaluate ctx q.machine locationExpr).1 := by
    rw [WordHashInteriorStore.evaluate_refinement,hq,hc,WordHashErasedWordProgram.evaluate_erasure]
  have hlast : WordHashInteriorStore.evaluate lastSlotExpr (WordHashInteriorErase.tail (WordHashInteriorErase.queried state.store))=
      (WordHashWordProgram.evaluate ctx l.1 lastSlotExpr).1 := by
    rw [WordHashInteriorStore.evaluate_refinement,hl,hlc,WordHashErasedWordProgram.evaluate_erasure]
  have hp : payload (loadedRaw (searchedRaw state))=
      (⟨(WordHashWordProgram.evaluate ctx q.machine locationExpr).1,(WordHashInteriorStore.machine state.store).packet.value,
        l.1.packet.key,l.1.packet.value⟩ : WordHashInteriorUnlink.Saved width) := by
    rw [loaded_payload,hloc]
    simp only [WordHashInteriorUnlink.read_packet,WordHashScalarLanguage.get,hl]
  have hi : isLast (loadedRaw (searchedRaw state))=decide
      ((WordHashWordProgram.evaluate ctx q.machine locationExpr).1.val=(WordHashWordProgram.evaluate ctx l.1 lastSlotExpr).1.val) := by
    rw [isLast,loaded_location,loaded_store,searched_store,hloc,hlast]
  simp only [legacyWork,loaded_bank,searched_bank,searched_store,loaded_store,hm,ht,htw,hp,hi]
  unfold WordHashABIErase.inside
  dsimp only
  change (if (WordHashWordProgram.test ctx q.machine WordHashWordErase.missing).1 then _ else _)=_
  simp only [ctx,q,l]
  by_cases missing : (WordHashWordProgram.test ctx q.machine WordHashWordErase.missing).1=true
  · dsimp only [ctx,q,l] at missing
    simp only [missing,ite_true,WordHashWordProgram.test_work] <;> rfl
  · dsimp only [ctx,q,l] at missing
    simp only [missing]
    by_cases tailMissing : (WordHashWordProgram.test ctx l.1 WordHashWordErase.loadMissing).1=true
    · dsimp only [ctx,q,l] at tailMissing
      simp only [tailMissing,ite_true,WordHashWordProgram.test_work] <;> rfl
    · dsimp only [ctx,q,l] at tailMissing
      simp only [tailMissing]
      by_cases last : (WordHashWordProgram.evaluate ctx q.machine locationExpr).1.val=
          (WordHashWordProgram.evaluate ctx l.1 lastSlotExpr).1.val
      all_goals dsimp only [ctx,q,l] at last
      all_goals simp_all [branchWork,locationExpr,lastSlotExpr,WordHashWordProgram.test_work,WordHashWordProgram.expression_work,currentBank,ctx,q,l]
      all_goals omega

theorem profile_legacy_bound {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : StackState width) :
    (insideProfile limit frame destination scratch state).2≤4096*legacyWork limit frame destination scratch state+200 := by
  have wf:=found_work (isLast (loadedRaw (searchedRaw state))) limit frame destination
    (currentBank (loadedRaw (searchedRaw state))) scratch (loadedRaw (searchedRaw state))
  unfold insideProfile legacyWork
  dsimp only
  simp only [←searched_erasure,←loaded_erasure,searched_work,loaded_work,guardWork]
  split
  · omega
  · split
    · omega
    · simp only [locationExpr,lastSlotExpr,WordHashWordProgram.expressionWork]
      omega

theorem legacy_minimum {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : StackState width) : 1≤legacyWork limit frame destination scratch state := by
  unfold legacyWork
  dsimp only
  split
  · omega
  · split <;> omega

theorem inside_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (state : StackState width) :
    (insideProfile limit frame destination scratch state).2≤
      8192*(WordHashABIErase.inside limit frame destination scratch
        (WordHashInteriorStore.context state.store) (WordHashInteriorStore.machine state.store)).1.work := by
  have h:=profile_legacy_bound limit frame destination scratch state
  have hm:=legacy_minimum limit frame destination scratch state
  rw [legacy_work_eq] at h hm
  omega

theorem erase_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (state : StackState width) :
    (eraseProfile limit frame destination heap scratch key state).2≤
      8192*(WordHashABIErase.erase limit frame destination heap scratch key).1.work := by
  let ready:=WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch (WordHashControlFrames.live frame destination) key (word width 0) .value state
  have hi:=inside_work limit frame destination scratch ready
  have hh:=WordHashInteriorBankCost.hashed_work limit frame destination heap scratch (WordHashControlFrames.live frame destination) key (word width 0) .value state
  have ha:=WordHashInteriorBankCost.hashed_abi limit frame destination heap scratch (WordHashControlFrames.live frame destination) key (word width 0) .value
  have hm:=WordHashInteriorBankCost.hashed_minimum limit frame destination heap scratch (WordHashControlFrames.live frame destination) key (word width 0) .value
  simp only [ready,WordHashInteriorBankCost.hashed_store] at hi
  rw [ha.1,ha.2] at hi
  unfold eraseProfile WordHashABIErase.erase
  dsimp only
  simp only [←WordHashInteriorBankCost.hashed_erasure]
  omega

end DynamicLexBFS.WordHashInteriorEraseCost
