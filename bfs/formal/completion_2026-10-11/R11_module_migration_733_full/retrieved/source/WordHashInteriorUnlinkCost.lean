module
public import WordHashInteriorHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorUnlinkCost
open WordHashLookupPacket
open WordHashFlatCaller (Store)
open WordHashInteriorStore (machine context)
open WordHashInteriorUnlink (Saved)

-- Logical word-stack model. Physical stack-pointer placement, overflow and
-- shared-RAM separation are further obligations, not assumptions here.
inductive SavedField where
  | address | next | key | value

def savedGet {width : Nat} (saved : Saved width) : SavedField → Word width
  | .address => saved.address
  | .next => saved.next
  | .key => saved.key
  | .value => saved.value

def savedPut {width : Nat} (saved : Saved width) (field : SavedField) (value : Word width) : Saved width :=
  match field with
  | .address => {saved with address:=value}
  | .next => {saved with next:=value}
  | .key => {saved with key:=value}
  | .value => {saved with value:=value}

structure StackState (width : Nat) where
  store : Store width
  words : List (Word width)
  saved : Saved width
  cursor : Word width

inductive Source where
  | register (location : WordHashCallerIR.Location)
  | saved (field : SavedField)
  | cursor
  | literal (value : Nat)

def read {width : Nat} (source : Source) (state : StackState width) : Word width :=
  match source with
  | .register location => state.store.registers location
  | .saved field => savedGet state.saved field
  | .cursor => state.cursor
  | .literal value => word width value

inductive Instruction where
  | push (source : Source)
  | pop (destination : SavedField)
  | rememberCursor
  | write (destination : WordHashCallerIR.Location) (source : Source)
  | wordCode (code : WordHashWordProgram.Code)
  | decrementFuel

def execute {width : Nat} (instruction : Instruction) (state : StackState width) : StackState width :=
  match instruction with
  | .push source => {state with words:=read source state::state.words}
  | .pop destination => match state.words with
    | [] => state
    | value::rest => {state with words:=rest,saved:=savedPut state.saved destination value}
  | .rememberCursor => {state with cursor:=state.store.registers (.packet false .cursor)}
  | .write destination source => {state with store:=WordHashFlatCaller.write state.store destination (read source state)}
  | .wordCode code => {state with store:=WordHashInteriorStore.run code state.store}
  | .decrementFuel => {state with store:=(WordHashFlatCaller.write state.store (.argument .initialized)
      (word width ((WordHashInteriorLookup.fuel state.store).val-1)))}

-- Source/destination read-write units are those of CallerIR/WordProgram.
-- Push: source read, stack-cell write, abstract SP increment (3).
-- Nonempty pop: guard/branch, cell read, destination write, SP decrement (5).
-- The four saved words and cursor are explicit auxiliary registers, not a
-- supplied future frame; pop and remember overwrite arbitrary old contents.
def instructionWork {width : Nat} (instruction : Instruction) (state : StackState width) : Nat :=
  match instruction with
  | .push _ => 3
  | .pop _ => if state.words.isEmpty then 2 else 5
  | .rememberCursor | .write _ _ => 2
  | .wordCode code => (WordHashInteriorStore.charged code state.store).2
  | .decrementFuel => 5

def run {width : Nat} : List Instruction → StackState width → StackState width
  | [],state => state
  | first::rest,state => run rest (execute first state)

def charged {width : Nat} : List Instruction → StackState width → StackState width × Nat
  | [],state => (state,1)
  | first::rest,state =>
    let tail:=charged rest (execute first state)
    (tail.1,instructionWork first state+tail.2+1)

theorem run_erasure {width : Nat} (code : List Instruction) (state : StackState width) : run code state=(charged code state).1 := by
  induction code generalizing state with
  | nil => rfl
  | cons first rest ih => simp only [run,charged,ih]

-- Encoding is a mathematical representation view, not an executed conversion.
def encodeSaved {width : Nat} (saved : Saved width) : List (Word width) := [saved.address,saved.next,saved.key,saved.value]
def encodeStack {width : Nat} (stack : List (Saved width)) : List (Word width) := stack.flatMap encodeSaved

def pushCode : List Instruction :=
  [.push (.register (.packet false .value)),.push (.register (.packet false .key)),
    .push (.register (.packet false .next)),.push (.register (.packet false .cursor))]

def popCode : List Instruction := [.pop .address,.pop .next,.pop .key,.pop .value]

def restoreCode : List Instruction :=
  [.rememberCursor,.write (.packet false .control) (.literal 0),.write (.packet false .fuel) (.literal 0),
   .write (.packet false .cursor) (.saved .address),.write (.packet false .query) (.literal 0),
   .write (.packet false .nodeTag) (.literal 1),.write (.packet false .key) (.saved .key),
   .write (.packet false .value) (.saved .value),.write (.packet false .next) .cursor,
   .write (.packet false .answerTag) (.literal 0),.write (.packet false .answer) (.literal 0)]

def backCode : List Instruction := [.write (.packet false .cursor) (.saved .address)]
def moveCode : List Instruction := [.wordCode WordHashWordUnlinkBlocks.moveCode,.decrementFuel]

theorem push_output {width : Nat} (state : StackState width) :
    run pushCode state={state with words:=(
      state.store.registers (.packet false .cursor)::state.store.registers (.packet false .next)::
        state.store.registers (.packet false .key)::state.store.registers (.packet false .value)::state.words)} := rfl

theorem push_work {width : Nat} (state : StackState width) : (charged pushCode state).2=17 := rfl

theorem pop_output {width : Nat} (state : StackState width) (saved : Saved width) (rest : List (Word width))
    (h : state.words=encodeSaved saved++rest) : run popCode state={state with words:=rest,saved:=saved} := by
  cases state with
  | mk store words old cursor =>
    dsimp only at h
    subst words
    cases saved
    rfl

theorem pop_work {width : Nat} (state : StackState width) (saved : Saved width) (rest : List (Word width))
    (h : state.words=encodeSaved saved++rest) : (charged popCode state).2=25 := by
  cases state with
  | mk store words old cursor =>
    dsimp only at h
    subst words
    rfl

theorem restore_output {width : Nat} (state : StackState width) :
    (run restoreCode state).store=WordHashInteriorUnlink.restore state.saved state.store := rfl

theorem restore_work {width : Nat} (state : StackState width) : (charged restoreCode state).2=34 := rfl

theorem back_output {width : Nat} (state : StackState width) :
    (run backCode state).store=WordHashFlatCaller.write state.store (.packet false .cursor) state.saved.address := rfl

theorem back_work {width : Nat} (state : StackState width) : (charged backCode state).2=4 := rfl

-- RecordLoad cannot change the cursor or loop argument words. This discharges
-- the actual save-site source dependency rather than postulating it.
def keepsCursor : WordHashWordProgram.Code → Prop
  | .skip | .store _ _ => True
  | .assign reg _ => reg≠WordHashScalarLanguage.Reg.cursor
  | .sequence a b | .branch _ a b => keepsCursor a ∧ keepsCursor b

instance keepsCursor_decidable : (code : WordHashWordProgram.Code) → Decidable (keepsCursor code)
  | .skip | .store _ _ => isTrue True.intro
  | .assign reg _ => inferInstanceAs (Decidable (reg≠WordHashScalarLanguage.Reg.cursor))
  | .sequence a b => WordHashInteriorLookup.readOnly_and (keepsCursor_decidable a) (keepsCursor_decidable b)
  | .branch _ a b => WordHashInteriorLookup.readOnly_and (keepsCursor_decidable a) (keepsCursor_decidable b)

theorem pure_cursor {width : Nat} (code : WordHashWordProgram.Code) (state : WordHashWordProgram.Machine width)
    (ctx : WordHashWordProgram.Context width) (h : keepsCursor code) :
    (WordHashErasedWordProgram.run ctx code state).packet.cursor=state.packet.cursor := by
  induction code generalizing state with
  | skip | store => rfl
  | assign reg expr =>
    cases reg <;> first | rfl | exact False.elim (h rfl)
  | sequence first second ihf ihs =>
    simp only [WordHashErasedWordProgram.run]
    rw [ihs _ h.2,ihf _ h.1]
  | branch test yes no ihy ihn =>
    simp only [WordHashErasedWordProgram.run]
    split
    · exact ihy state h.1
    · exact ihn state h.2

theorem load_keeps_cursor : keepsCursor WordHashWordRecordLoad.loadCode := by decide

theorem load_cursor {width : Nat} (state : Store width) :
    (WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state).registers (.packet false .cursor)=
      state.registers (.packet false .cursor) := by
  have h:=congrArg (fun out=>out.packet.cursor) (WordHashInteriorStore.machine_run WordHashWordRecordLoad.loadCode state)
  rw [pure_cursor _ _ _ load_keeps_cursor] at h
  exact h

theorem push_at_load {width : Nat} (before : Store width) (words : List (Word width)) (old : Saved width) (cursor : Word width) :
    (run pushCode ⟨WordHashInteriorStore.run WordHashWordRecordLoad.loadCode before,words,old,cursor⟩).words=
      encodeSaved (WordHashInteriorUnlink.save before (WordHashInteriorStore.run WordHashWordRecordLoad.loadCode before))++words := by
  rw [push_output]
  simp only [encodeSaved,WordHashInteriorUnlink.save,List.cons_append,List.nil_append]
  rw [load_cursor]


def instructionBound : Instruction → Nat
  | .push _ => 3
  | .pop _ => 5
  | .rememberCursor | .write _ _ => 2
  | .wordCode code => WordHashWordProgram.bound code
  | .decrementFuel => 5

def bound : List Instruction → Nat
  | [] => 1
  | first::rest => instructionBound first+bound rest+1

theorem instruction_bound {width : Nat} (instruction : Instruction) (state : StackState width) :
    instructionWork instruction state≤instructionBound instruction := by
  cases instruction with
  | push | rememberCursor | write | decrementFuel => exact Nat.le_refl _
  | pop => simp only [instructionWork,instructionBound];split <;> decide
  | wordCode code => exact WordHashInteriorStore.work_bound code state.store

theorem work_bound {width : Nat} (code : List Instruction) (state : StackState width) : (charged code state).2≤bound code := by
  induction code generalizing state with
  | nil => exact Nat.le_refl _
  | cons first rest ih =>
    have hf:=instruction_bound first state
    have ht:=ih (execute first state)
    simp only [charged,bound]
    omega

theorem move_output {width : Nat} (state : StackState width) :
    (run moveCode state).store=WordHashInteriorUnlink.entered state.store state.store := by rfl

theorem move_work {width : Nat} (state : StackState width) : (charged moveCode state).2=10 := rfl

def blank {width : Nat} : Saved width := ⟨word width 0,word width 0,word width 0,word width 0⟩

-- The backend threads the existing word stack. It never flattens/re-encodes
-- the caller stack during execution; encodeStack occurs only in proof views.
-- Continue the ACTUAL loaded value; the data runtime must not read it again.
abbrev continueLoaded {width : Nat} (loaded : StackState width) : StackState width :=
  run moveCode (run pushCode loaded)

abbrev descend {width : Nat} (state : StackState width) : StackState width :=
  let loaded:={state with store:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store}
  continueLoaded loaded

theorem continue_loaded {width : Nat} (state : StackState width) :
    continueLoaded {state with store:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store}=descend state := rfl

theorem descend_store {width : Nat} (state : StackState width) : (descend state).store=
    WordHashInteriorUnlink.entered state.store (WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store) := by
  simp only [descend,continueLoaded,push_output,move_output]
  unfold WordHashInteriorUnlink.entered
  rw [show WordHashInteriorLookup.fuel (WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store)=WordHashInteriorLookup.fuel state.store from
    WordHashInteriorKernels.word_argument WordHashWordRecordLoad.loadCode state.store .initialized]

theorem move_words {width : Nat} (state : StackState width) : (run moveCode state).words=state.words := rfl

theorem descend_words {width : Nat} (state : StackState width) : (descend state).words=
    encodeSaved (WordHashInteriorUnlink.save state.store (WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store))++state.words := by
  unfold descend continueLoaded
  dsimp only
  rw [move_words]
  exact push_at_load state.store state.words state.saved state.cursor

abbrev continueLoadedProfile {width : Nat} (loaded : StackState width) : StackState width × Nat :=
  let pushed:=charged pushCode loaded
  let moved:=charged moveCode pushed.1
  (moved.1,pushed.2+moved.2+2)

-- Compatibility proof abbreviation: its load is charged by the caller.
abbrev descendProfile {width : Nat} (state : StackState width) : StackState width × Nat :=
  continueLoadedProfile {state with store:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store}

theorem continue_loaded_profile {width : Nat} (state : StackState width) :
    continueLoadedProfile {state with store:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store}=descendProfile state := rfl

theorem continue_loaded_erasure {width : Nat} (loaded : StackState width) :
    continueLoaded loaded=(continueLoadedProfile loaded).1 := by
  simp only [continueLoaded,←run_erasure]

theorem descend_profile_erasure {width : Nat} (state : StackState width) : descend state=(descendProfile state).1 := by
  simp only [descend,continue_loaded_erasure]

theorem continue_loaded_profile_work {width : Nat} (loaded : StackState width) :
    (continueLoadedProfile loaded).2=29 := rfl

theorem descend_profile_work {width : Nat} (state : StackState width) : (descendProfile state).2=29 := rfl

-- Counter-free, word-stack backend. Only the existing StackState is threaded.
def unlinkRaw {width : Nat} (state : StackState width) : StackState width :=
  if _hz : (WordHashInteriorLookup.fuel state.store).val=0 then state else
    if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull state.store then state else
      let loaded:={state with store:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store}
      if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded.store then loaded else
        if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch loaded.store then
          execute (.wordCode WordHashWordUnlinkBlocks.clearCode) loaded
        else
          let tail:=unlinkRaw (continueLoaded loaded)
          let popped:=run popCode tail
          if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then run backCode popped else
            execute (.wordCode WordHashWordUnlinkBlocks.writeCode) (run restoreCode popped)
termination_by (WordHashInteriorLookup.fuel state.store).val
decreasing_by
  change (WordHashInteriorLookup.fuel (descend state).store).val<(WordHashInteriorLookup.fuel state.store).val
  rw [descend_store,WordHashInteriorUnlink.entered_fuel,
    word_value width _ (by have h:=(WordHashInteriorLookup.fuel state.store).isLt;omega)]
  omega

-- Charged execution of that same backend. All primitive program charges refer
-- to actual phase inputs; no stack size or ready-frame contract is supplied.
def profile {width : Nat} (state : StackState width) : StackState width × Nat :=
  if _hz : (WordHashInteriorLookup.fuel state.store).val=0 then (state,4) else
    let n:=WordHashWordProgram.testWork WordHashWordUnlinkBlocks.isNull
    if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull state.store then (state,4+n+1) else
      let loaded:={state with store:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store}
      let load:=(WordHashInteriorStore.charged WordHashWordRecordLoad.loadCode state.store).2
      let m:=WordHashWordProgram.testWork WordHashWordUnlinkBlocks.isMissing
      if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded.store then (loaded,4+n+1+load+m+1) else
        let k:=WordHashWordProgram.testWork WordHashWordUnlinkBlocks.isMatch
        let base:=4+n+1+load+m+1+k+1
        if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch loaded.store then
          (execute (.wordCode WordHashWordUnlinkBlocks.clearCode) loaded,
            base+instructionWork (.wordCode WordHashWordUnlinkBlocks.clearCode) loaded+2)
        else
          let moved:=continueLoadedProfile loaded
          let tail:=profile moved.1
          let popped:=charged popCode tail.1
          let common:=base+moved.2+tail.2+popped.2+4
          if (popped.1.store.registers (.packet false .cursor)).val=popped.1.saved.next.val then
            let back:=charged backCode popped.1
            (back.1,common+back.2+2)
          else
            let restored:=charged restoreCode popped.1
            (execute (.wordCode WordHashWordUnlinkBlocks.writeCode) restored.1,
              common+restored.2+instructionWork (.wordCode WordHashWordUnlinkBlocks.writeCode) restored.1+2)
termination_by (WordHashInteriorLookup.fuel state.store).val
decreasing_by
  change (WordHashInteriorLookup.fuel (descendProfile state).1.store).val<(WordHashInteriorLookup.fuel state.store).val
  rw [←descend_profile_erasure,descend_store,WordHashInteriorUnlink.entered_fuel,
    word_value width _ (by have h:=(WordHashInteriorLookup.fuel state.store).isLt;omega)]
  omega

theorem profile_erasure {width : Nat} (state : StackState width) : unlinkRaw state=(profile state).1 := by
  generalize hn : (WordHashInteriorLookup.fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (WordHashInteriorLookup.fuel state.store).val=0
    · simp [unlinkRaw,profile,hz]
    · have hd : (WordHashInteriorLookup.fuel (descend state).store).val<(WordHashInteriorLookup.fuel state.store).val := by
        rw [descend_store,WordHashInteriorUnlink.entered_fuel,
          word_value width _ (by have h:=(WordHashInteriorLookup.fuel state.store).isLt;omega)];omega
      have hi:=ih _ hd (descend state) rfl
      rw [unlinkRaw,profile]
      simp only [hz,dite_false,continue_loaded]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · simp only [←run_erasure]
            rw [←hi]
            split <;> simp_all only []

theorem back_words {width : Nat} (state : StackState width) : (run backCode state).words=state.words := rfl

theorem restore_words {width : Nat} (state : StackState width) : (run restoreCode state).words=state.words := rfl

def observe {width : Nat} (state : StackState width) : Store width × List (Word width) := (state.store,state.words)
def sourceView {width : Nat} (extra : List (Word width)) (out : Store width × List (Saved width)) : Store width × List (Word width) :=
  (out.1,encodeStack out.2++extra)

theorem raw_refinement {width : Nat} (state : StackState width) (stack : List (Saved width)) (extra : List (Word width))
    (hwords : state.words=encodeStack stack++extra) :
    observe (unlinkRaw state)=sourceView extra (WordHashInteriorUnlink.unlink stack state.store) := by
  generalize hn : (WordHashInteriorLookup.fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state stack with
  | ind n ih =>
    subst n
    by_cases hz : (WordHashInteriorLookup.fuel state.store).val=0
    · simp [unlinkRaw,WordHashInteriorUnlink.unlink,hz,observe,sourceView,hwords]
    · let loaded:=WordHashInteriorStore.run WordHashWordRecordLoad.loadCode state.store
      let frame:=WordHashInteriorUnlink.save state.store loaded
      let entered:=WordHashInteriorUnlink.entered state.store loaded
      have hd : (WordHashInteriorLookup.fuel (descend state).store).val<(WordHashInteriorLookup.fuel state.store).val := by
        rw [descend_store,WordHashInteriorUnlink.entered_fuel,
          word_value width _ (by have h:=(WordHashInteriorLookup.fuel state.store).isLt;omega)];omega
      have hdesc : (descend state).words=encodeStack (frame::stack)++extra := by
        rw [descend_words,hwords]
        simp only [encodeStack,List.flatMap_cons,List.append_assoc]
        rfl
      have hi:=ih _ hd (state:=descend state) (stack:=frame::stack) hdesc rfl
      rw [descend_store] at hi
      have hm:=congrArg Prod.fst hi
      have hw:=congrArg Prod.snd hi
      simp only [observe,sourceView] at hm hw
      have hs:=congrArg (fun out=>out.2.2) (WordHashInteriorUnlink.unlink_refinement (frame::stack) entered)
      simp only [WordHashInteriorUnlink.observe] at hs
      change (WordHashInteriorUnlink.unlink (frame::stack) entered).2=frame::stack at hs
      change (unlinkRaw (descend state)).store=(WordHashInteriorUnlink.unlink (frame::stack) entered).1 at hm
      change (unlinkRaw (descend state)).words=encodeStack (WordHashInteriorUnlink.unlink (frame::stack) entered).2++extra at hw
      rw [hs] at hw
      have hp:=pop_output (unlinkRaw (descend state)) frame (encodeStack stack++extra) hw
      rw [unlinkRaw,WordHashInteriorUnlink.unlink]
      simp only [hz,dite_false,continue_loaded]
      split
      · simp only [observe,sourceView,hwords]
      · split
        · simp only [observe,sourceView,hwords]
        · split
          · simp only [observe,sourceView,execute,hwords]
          · rw [hs,hp]
            generalize ht : unlinkRaw (descend state)=returned at hm ⊢
            simp only [hm]
            split
            · simp_all only [observe,sourceView,back_output,back_words] <;> rfl
            · simp_all only [observe,sourceView,execute,restore_output,restore_words] <;> rfl

-- Coarse uniform comparison is intentional: it counts real stack operations,
-- and does not rely on a small observed bucket or a free frame-copy contract.
theorem work_comparison {width : Nat} (state : StackState width) :
    (profile state).2≤128*(WordHashWordUnlink.execute (context state.store)
      (WordHashInteriorLookup.fuel state.store) (machine state.store)).work := by
  generalize hn : (WordHashInteriorLookup.fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state with
  | ind n ih =>
    subst n
    by_cases hz : (WordHashInteriorLookup.fuel state.store).val=0
    · simp [profile,WordHashWordUnlink.execute,hz]
    · have hd : (WordHashInteriorLookup.fuel (descend state).store).val<(WordHashInteriorLookup.fuel state.store).val := by
        rw [descend_store,WordHashInteriorUnlink.entered_fuel,
          word_value width _ (by have h:=(WordHashInteriorLookup.fuel state.store).isLt;omega)];omega
      have hi:=ih _ hd (descend state) rfl
      simp only [descend_store,WordHashInteriorUnlink.entered_context,WordHashInteriorUnlink.entered_fuel,
        WordHashInteriorUnlink.entered_machine,WordHashInteriorStore.context_run,WordHashInteriorStore.machine_run,
        WordHashErasedWordProgram.run_erasure] at hi
      have hp : (charged popCode (profile (descend state)).1).2≤25 := work_bound popCode _
      have hw : instructionWork (.wordCode WordHashWordUnlinkBlocks.writeCode)
          (charged restoreCode (charged popCode (profile (descend state)).1).1).1≤192 :=
        Nat.le_trans (WordHashInteriorStore.work_bound WordHashWordUnlinkBlocks.writeCode _) (by decide)
      simp only [instructionWork,←run_erasure] at hw
      rw [profile,WordHashWordUnlink.execute]
      simp only [hz,dite_false,WordHashInteriorStore.test_refinement,WordHashErasedWordProgram.test_erasure,
        WordHashInteriorStore.machine_run,WordHashInteriorStore.context_run,WordHashErasedWordProgram.run_erasure,
        WordHashInteriorStore.exact_work,WordHashWordProgram.test_work]
      split
      · dsimp only
        omega
      · split
        · dsimp only
          omega
        · split
          · simp only [instructionWork,WordHashInteriorStore.exact_work,
              WordHashInteriorStore.machine_run,WordHashInteriorStore.context_run,WordHashErasedWordProgram.run_erasure]
            omega
          · simp only [←run_erasure,continue_loaded,push_work,move_work,back_work,restore_work,instructionWork]
            split <;> split <;> dsimp only <;> omega
end DynamicLexBFS.WordHashInteriorUnlinkCost
