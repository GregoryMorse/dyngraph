module
public import WordHashInteriorUnlinkCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorKernelCost
open WordHashLookupPacket
open WordHashFlatCaller (Store)
open WordHashInteriorStore (machine context)
open WordHashInteriorUnlinkCost (StackState)

def rootPushCode : List WordHashInteriorUnlinkCost.Instruction :=
  [.push (.literal 0),.push (.literal 0),.push (.literal 0),.push (.register (.packet false .query))]

def headCode : List WordHashInteriorUnlinkCost.Instruction :=
  [.write (.packet false .query) (.saved .address),.write (.packet false .value) (.register (.packet false .cursor)),
    .write (.packet false .fuel) (.register (.context .live))]

theorem root_push_output {width : Nat} (state : StackState width) :
    WordHashInteriorUnlinkCost.run rootPushCode state={state with words:=WordHashInteriorUnlinkCost.encodeSaved (WordHashInteriorKernels.rootFrame state.store)++state.words} := rfl

theorem root_push_work {width : Nat} (state : StackState width) : (WordHashInteriorUnlinkCost.charged rootPushCode state).2=17 := rfl

theorem head_store {width : Nat} (state : StackState width) :
    (WordHashInteriorUnlinkCost.run headCode state).store=WordHashInteriorKernels.headInputs state.saved.address state.store := rfl

theorem head_words {width : Nat} (state : StackState width) : (WordHashInteriorUnlinkCost.run headCode state).words=state.words := rfl

theorem head_work {width : Nat} (state : StackState width) : (WordHashInteriorUnlinkCost.charged headCode state).2=10 := rfl

def prepared {width : Nat} (state : StackState width) : StackState width :=
  let seeded:=WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordUnlinkBound.setupCode) state
  {seeded with store:=(WordHashFlatCaller.write seeded.store (.argument .initialized)
    (WordHashInteriorStore.evaluate (.add (.metadata .live) (.literal 1)) seeded.store))}

theorem prepared_store {width : Nat} (state : StackState width) :
    (prepared state).store=WordHashInteriorKernels.unlinkPrepared state.store := rfl

theorem prepared_words {width : Nat} (state : StackState width) : (prepared state).words=state.words := rfl

def prepareCharge {width : Nat} (state : StackState width) : Nat :=
  WordHashInteriorUnlinkCost.instructionWork (.wordCode WordHashWordUnlinkBound.setupCode) state+
    WordHashWordProgram.expressionWork (.add (.metadata .live) (.literal 1))+1+2

theorem prepare_charge {width : Nat} (state : StackState width) :
    prepareCharge state=(WordHashWordProgram.run (context state.store) WordHashWordUnlinkBound.setupCode (machine state.store)).2+
      (WordHashWordProgram.evaluate (context state.store)
        (WordHashWordProgram.run (context state.store) WordHashWordUnlinkBound.setupCode (machine state.store)).1
        (.add (.metadata .live) (.literal 1))).2+1+2 := by
  simp only [prepareCharge,WordHashInteriorUnlinkCost.instructionWork,WordHashInteriorStore.exact_work,WordHashWordProgram.expression_work]

-- The existing caller word-stack suffix is passed through unchanged; the root
-- bucket is pushed before setup and read back only by the actual pop program.
def unlinkChainRaw {width : Nat} (state : StackState width) : StackState width :=
  let pushed:=WordHashInteriorUnlinkCost.run rootPushCode state
  let ready:=prepared pushed
  let tail:=WordHashInteriorUnlinkCost.unlinkRaw ready
  let popped:=WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.popCode tail
  let headed:=WordHashInteriorUnlinkCost.run headCode popped
  WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordHeadWrite.writeHeadCode) headed

theorem chain_store {width : Nat} (state : StackState width) :
    (unlinkChainRaw state).store=WordHashInteriorKernels.unlinkChain state.store := by
  let ready:=prepared (WordHashInteriorUnlinkCost.run rootPushCode state)
  let root:=WordHashInteriorKernels.rootFrame state.store
  have hpready : ready.store=WordHashInteriorKernels.unlinkPrepared state.store := by
    simp only [ready,prepared_store,root_push_output]
  have hwready : ready.words=WordHashInteriorUnlinkCost.encodeStack [root]++state.words := by
    simp only [ready,prepared_words,root_push_output]
    rfl
  have h:=WordHashInteriorUnlinkCost.raw_refinement ready [root] state.words hwready
  rw [hpready] at h
  have hs:=congrArg (fun out=>out.2.2)
    (WordHashInteriorUnlink.unlink_refinement [root] (WordHashInteriorKernels.unlinkPrepared state.store))
  simp only [WordHashInteriorUnlink.observe] at hs
  have hm:=congrArg Prod.fst h
  have hw:=congrArg Prod.snd h
  simp only [WordHashInteriorUnlinkCost.observe,WordHashInteriorUnlinkCost.sourceView] at hm hw
  rw [hs] at hw
  have hpop:=WordHashInteriorUnlinkCost.pop_output (WordHashInteriorUnlinkCost.unlinkRaw ready) root state.words hw
  unfold unlinkChainRaw WordHashInteriorKernels.unlinkChain
  dsimp only
  rw [hpop,hs]
  simp only [WordHashInteriorUnlinkCost.execute,head_store,hm]
  rfl

theorem chain_words {width : Nat} (state : StackState width) : (unlinkChainRaw state).words=state.words := by
  let ready:=prepared (WordHashInteriorUnlinkCost.run rootPushCode state)
  let root:=WordHashInteriorKernels.rootFrame state.store
  have hpready : ready.store=WordHashInteriorKernels.unlinkPrepared state.store := by
    simp only [ready,prepared_store,root_push_output]
  have hwready : ready.words=WordHashInteriorUnlinkCost.encodeStack [root]++state.words := by
    simp only [ready,prepared_words,root_push_output]
    rfl
  have h:=congrArg Prod.snd (WordHashInteriorUnlinkCost.raw_refinement ready [root] state.words hwready)
  rw [hpready] at h
  have hs:=congrArg (fun out=>out.2.2)
    (WordHashInteriorUnlink.unlink_refinement [root] (WordHashInteriorKernels.unlinkPrepared state.store))
  simp only [WordHashInteriorUnlink.observe] at hs
  simp only [WordHashInteriorUnlinkCost.observe,WordHashInteriorUnlinkCost.sourceView] at h
  rw [hs] at h
  have hpop:=WordHashInteriorUnlinkCost.pop_output (WordHashInteriorUnlinkCost.unlinkRaw ready) root state.words h
  unfold unlinkChainRaw
  dsimp only
  rw [hpop]
  simp only [WordHashInteriorUnlinkCost.execute,head_words]

def chainProfile {width : Nat} (state : StackState width) : StackState width × Nat :=
  let pushed:=WordHashInteriorUnlinkCost.charged rootPushCode state
  let ready:=prepared pushed.1
  let tail:=WordHashInteriorUnlinkCost.profile ready
  let popped:=WordHashInteriorUnlinkCost.charged WordHashInteriorUnlinkCost.popCode tail.1
  let headed:=WordHashInteriorUnlinkCost.charged headCode popped.1
  (WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordHeadWrite.writeHeadCode) headed.1,
    pushed.2+prepareCharge pushed.1+tail.2+popped.2+headed.2+
      WordHashInteriorUnlinkCost.instructionWork (.wordCode WordHashWordHeadWrite.writeHeadCode) headed.1+6)

theorem chain_profile_erasure {width : Nat} (state : StackState width) : unlinkChainRaw state=(chainProfile state).1 := by
  simp only [unlinkChainRaw,chainProfile,←WordHashInteriorUnlinkCost.run_erasure,←WordHashInteriorUnlinkCost.profile_erasure]

theorem chain_work_comparison {width : Nat} (state : StackState width) :
    (chainProfile state).2≤256*(WordHashWordUnlinkBound.executeChain (context state.store) (machine state.store)).work := by
  let ready:=prepared (WordHashInteriorUnlinkCost.run rootPushCode state)
  have hu:=WordHashInteriorUnlinkCost.work_comparison ready
  simp only [ready,prepared_store,root_push_output] at hu
  rw [WordHashInteriorKernels.unlink_prepared_context,WordHashInteriorKernels.unlink_prepared_fuel,
    WordHashInteriorKernels.unlink_prepared_machine,WordHashErasedWordProgram.run_erasure,
    WordHashErasedWordProgram.evaluate_erasure] at hu
  have hp : (WordHashInteriorUnlinkCost.charged WordHashInteriorUnlinkCost.popCode (WordHashInteriorUnlinkCost.profile ready).1).2≤25 := WordHashInteriorUnlinkCost.work_bound WordHashInteriorUnlinkCost.popCode _
  have hw : WordHashInteriorUnlinkCost.instructionWork (.wordCode WordHashWordHeadWrite.writeHeadCode)
      (WordHashInteriorUnlinkCost.run headCode (WordHashInteriorUnlinkCost.run WordHashInteriorUnlinkCost.popCode (WordHashInteriorUnlinkCost.profile ready).1))≤128 :=
    Nat.le_trans (WordHashInteriorStore.work_bound WordHashWordHeadWrite.writeHeadCode _) (by decide)
  simp only [ready,root_push_output] at hp hw
  unfold chainProfile WordHashWordUnlinkBound.executeChain
  dsimp only
  simp only [←WordHashInteriorUnlinkCost.run_erasure,root_push_work,head_work,prepare_charge,root_push_output,
    WordHashWordProgram.expression_work]
  omega

def queryRaw {width : Nat} (state : StackState width) : StackState width :=
  {state with store:=WordHashInteriorLookup.query state.store}

def queryProfile {width : Nat} (state : StackState width) : StackState width × Nat :=
  let seed:=WordHashInteriorStore.charged WordHashWordQueryProgram.setupCode state.store
  let entered:=WordHashFlatCaller.write seed.1 (.argument .initialized)
    (WordHashInteriorStore.evaluate WordHashWordQueryProgram.budgetCode seed.1)
  let tail:=WordHashInteriorLookup.profile entered
  ({state with store:=tail.1},seed.2+WordHashWordProgram.expressionWork WordHashWordQueryProgram.budgetCode+1+2+tail.2)

theorem query_profile_erasure {width : Nat} (state : StackState width) : queryRaw state=(queryProfile state).1 := by
  simp only [queryRaw,queryProfile,WordHashInteriorLookup.query,WordHashInteriorLookup.prepared,
    ←WordHashInteriorStore.run_erasure,←WordHashInteriorLookup.profile_erasure]

theorem query_charge {width : Nat} (state : StackState width) :
    (queryProfile state).2=WordHashInteriorLookup.queryCharge state.store := by
  simp only [queryProfile,WordHashInteriorLookup.queryCharge,WordHashInteriorLookup.prepared,
    ←WordHashInteriorStore.run_erasure]

theorem query_work {width : Nat} (state : StackState width) :
    (queryProfile state).2=(WordHashWordQueryProgram.execute (context state.store) (machine state.store)).work := by
  rw [query_charge,WordHashInteriorLookup.exact_query_work]

def overwriteInputsCode : List WordHashInteriorUnlinkCost.Instruction := [.write (.packet false .query) (.register (.argument .live))]

theorem overwrite_inputs_store {width : Nat} (state : StackState width) :
    (WordHashInteriorUnlinkCost.run overwriteInputsCode state).store=WordHashInteriorKernels.overwriteInputs state.store := rfl

theorem overwrite_inputs_words {width : Nat} (state : StackState width) :
    (WordHashInteriorUnlinkCost.run overwriteInputsCode state).words=state.words := rfl

theorem overwrite_inputs_work {width : Nat} (state : StackState width) : (WordHashInteriorUnlinkCost.charged overwriteInputsCode state).2=4 := rfl

def overwriteRaw {width : Nat} (state : StackState width) : StackState width :=
  let searched:=queryRaw state
  let inputs:=WordHashInteriorUnlinkCost.run overwriteInputsCode searched
  WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordOverwrite.suffixCode) inputs

def overwriteProfile {width : Nat} (state : StackState width) : StackState width × Nat :=
  let searched:=queryProfile state
  let inputs:=WordHashInteriorUnlinkCost.charged overwriteInputsCode searched.1
  (WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordOverwrite.suffixCode) inputs.1,
    searched.2+inputs.2+WordHashInteriorUnlinkCost.instructionWork (.wordCode WordHashWordOverwrite.suffixCode) inputs.1+2)

theorem overwrite_profile_erasure {width : Nat} (state : StackState width) : overwriteRaw state=(overwriteProfile state).1 := by
  simp only [overwriteRaw,overwriteProfile,←query_profile_erasure,←WordHashInteriorUnlinkCost.run_erasure]

theorem overwrite_store {width : Nat} (state : StackState width) :
    (overwriteRaw state).store=WordHashInteriorKernels.overwrite state.store := by
  unfold overwriteRaw WordHashInteriorKernels.overwrite
  dsimp only
  simp only [WordHashInteriorUnlinkCost.execute,overwrite_inputs_store,queryRaw]

theorem overwrite_words {width : Nat} (state : StackState width) : (overwriteRaw state).words=state.words := by
  unfold overwriteRaw
  dsimp only
  simp only [WordHashInteriorUnlinkCost.execute,overwrite_inputs_words,queryRaw]

theorem overwrite_work {width : Nat} (state : StackState width) :
    (overwriteProfile state).2=(WordHashWordOverwrite.execute (context state.store)
      (state.store.registers (.argument .live)) (machine state.store)).work+2 := by
  unfold overwriteProfile
  dsimp only
  simp only [←query_profile_erasure,overwrite_inputs_work,←WordHashInteriorUnlinkCost.run_erasure]
  rw [query_work]
  simp only [WordHashInteriorUnlinkCost.instructionWork,WordHashInteriorStore.exact_work,overwrite_inputs_store,queryRaw]
  rw [WordHashInteriorKernels.overwrite_inputs_context,WordHashInteriorKernels.overwrite_inputs_machine,
    WordHashInteriorKernels.query_replacement,(WordHashInteriorLookup.query_refinement state.store).1,
    (WordHashInteriorLookup.query_refinement state.store).2.2,WordHashErasedKernels.query_erasure]
  unfold WordHashWordOverwrite.execute
  dsimp only
  omega

def callerRaw {width : Nat} (code : WordHashCallerIR.Code) (state : StackState width) : StackState width :=
  {state with store:=WordHashFlatCaller.run code state.store}

def callerProfile {width : Nat} (code : WordHashCallerIR.Code) (state : StackState width) : StackState width × Nat :=
  let out:=WordHashFlatCaller.charged code state.store
  ({state with store:=out.1},out.2)

theorem caller_profile_erasure {width : Nat} (code : WordHashCallerIR.Code) (state : StackState width) :
    callerRaw code state=(callerProfile code state).1 := by
  simp only [callerRaw,callerProfile,WordHashFlatCaller.run_erasure]

theorem caller_profile_bound {width : Nat} (code : WordHashCallerIR.Code) (state : StackState width) :
    (callerProfile code state).2≤WordHashCallerIR.bound code := WordHashFlatCaller.work_bound code state.store

def putInputsCode : List WordHashInteriorUnlinkCost.Instruction :=
  [.write (.packet false .fuel) (.register (.packet false .value)),.write (.packet false .value) (.register (.argument .live))]

theorem put_inputs_store {width : Nat} (state : StackState width) :
    (WordHashInteriorUnlinkCost.run putInputsCode state).store=WordHashInteriorKernels.putInputs state.store := rfl

theorem put_inputs_words {width : Nat} (state : StackState width) : (WordHashInteriorUnlinkCost.run putInputsCode state).words=state.words := rfl

theorem put_inputs_work {width : Nat} (state : StackState width) : (WordHashInteriorUnlinkCost.charged putInputsCode state).2=7 := rfl

def putStoredRaw {width : Nat} (state : StackState width) : StackState width :=
  let saved:=callerRaw WordHashCallerIR.saveCode state
  let searched:=queryRaw saved
  if WordHashInteriorStore.test WordHashWordPut.missing searched.store then
    if WordHashInteriorStore.test WordHashWordPut.room searched.store then
      let restored:=callerRaw WordHashCallerIR.restoreCode searched
      let inputs:=WordHashInteriorUnlinkCost.run putInputsCode restored
      let added:=WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordInsert.code) inputs
      WordHashInteriorUnlinkCost.execute (.wordCode (.assign .answerTag (.literal 1))) added
    else WordHashInteriorUnlinkCost.execute (.wordCode (WordHashWordPut.finishCode false)) searched
  else
    let restored:=callerRaw WordHashCallerIR.restoreCode searched
    let changed:=overwriteRaw restored
    WordHashInteriorUnlinkCost.execute (.wordCode (WordHashWordPut.finishCode true)) changed

theorem put_stored_store {width : Nat} (state : StackState width) :
    (putStoredRaw state).store=WordHashInteriorKernels.putStored state.store := by
  unfold putStoredRaw WordHashInteriorKernels.putStored WordHashInteriorKernels.backedQuery
  dsimp only
  simp only [callerRaw,queryRaw]
  split
  · simp_all
    split
    · simp_all [WordHashInteriorUnlinkCost.execute,put_inputs_store]
    · simp_all [WordHashInteriorUnlinkCost.execute]
  · simp_all [WordHashInteriorUnlinkCost.execute,overwrite_store]

theorem put_stored_words {width : Nat} (state : StackState width) : (putStoredRaw state).words=state.words := by
  unfold putStoredRaw
  dsimp only
  split
  · split
    · simp only [WordHashInteriorUnlinkCost.execute,put_inputs_words,callerRaw,queryRaw]
    · rfl
  · simp only [WordHashInteriorUnlinkCost.execute,overwrite_words,callerRaw,queryRaw]

def putStoredProfile {width : Nat} (state : StackState width) : StackState width × Nat :=
  let saved:=callerProfile WordHashCallerIR.saveCode state
  let searched:=queryProfile saved.1
  let common:=saved.2+searched.2+2+WordHashWordProgram.testWork WordHashWordPut.missing+1
  if WordHashInteriorStore.test WordHashWordPut.missing searched.1.store then
    if WordHashInteriorStore.test WordHashWordPut.room searched.1.store then
      let restored:=callerProfile WordHashCallerIR.restoreCode searched.1
      let inputs:=WordHashInteriorUnlinkCost.charged putInputsCode restored.1
      let added:=WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordInsert.code) inputs.1
      let room:=WordHashWordProgram.testWork WordHashWordPut.room+1
      (WordHashInteriorUnlinkCost.execute (.wordCode (.assign .answerTag (.literal 1))) added,
        common+room+restored.2+inputs.2+WordHashInteriorUnlinkCost.instructionWork (.wordCode WordHashWordInsert.code) inputs.1+
          WordHashInteriorUnlinkCost.instructionWork (.wordCode (.assign .answerTag (.literal 1))) added+4)
    else
      (WordHashInteriorUnlinkCost.execute (.wordCode (WordHashWordPut.finishCode false)) searched.1,
        common+WordHashWordProgram.testWork WordHashWordPut.room+1+
          WordHashInteriorUnlinkCost.instructionWork (.wordCode (WordHashWordPut.finishCode false)) searched.1+1)
  else
    let restored:=callerProfile WordHashCallerIR.restoreCode searched.1
    let changed:=overwriteProfile restored.1
    (WordHashInteriorUnlinkCost.execute (.wordCode (WordHashWordPut.finishCode true)) changed.1,
      common+restored.2+changed.2+WordHashInteriorUnlinkCost.instructionWork (.wordCode (WordHashWordPut.finishCode true)) changed.1+3)

theorem put_stored_profile_erasure {width : Nat} (state : StackState width) : putStoredRaw state=(putStoredProfile state).1 := by
  simp only [putStoredRaw,putStoredProfile,←caller_profile_erasure,←query_profile_erasure,
    ←WordHashInteriorUnlinkCost.run_erasure,←overwrite_profile_erasure]
  split
  · split <;> rfl
  · rfl

theorem backed_missing {width : Nat} (state : StackState width) :
    WordHashInteriorStore.test WordHashWordPut.missing (queryRaw (callerRaw WordHashCallerIR.saveCode state)).store=
      (WordHashWordProgram.test (context state.store)
        (WordHashWordQueryProgram.execute (context state.store) (machine state.store)).machine WordHashWordPut.missing).1 := by
  change WordHashInteriorStore.test WordHashWordPut.missing (WordHashInteriorKernels.backedQuery state.store)=_
  rw [WordHashInteriorStore.test_refinement,WordHashInteriorKernels.backed_query_context,
    WordHashInteriorKernels.backed_query_machine,WordHashErasedKernels.query_erasure,WordHashErasedWordProgram.test_erasure]

theorem backed_room {width : Nat} (state : StackState width) :
    WordHashInteriorStore.test WordHashWordPut.room (queryRaw (callerRaw WordHashCallerIR.saveCode state)).store=
      (WordHashWordProgram.test (context state.store) (machine state.store) WordHashWordPut.room).1 := by
  change WordHashInteriorStore.test WordHashWordPut.room (WordHashInteriorKernels.backedQuery state.store)=_
  rw [WordHashInteriorKernels.room_test _ (machine state.store),WordHashInteriorKernels.backed_query_context,
    WordHashErasedWordProgram.test_erasure]

theorem saved_query_work {width : Nat} (state : StackState width) :
    (queryProfile (callerRaw WordHashCallerIR.saveCode state)).2=
      (WordHashWordQueryProgram.execute (context state.store) (machine state.store)).work := by
  rw [query_work]
  simp only [callerRaw,WordHashInteriorKernels.save_context,WordHashInteriorKernels.save_machine]

theorem restored_input_context {width : Nat} (state : StackState width) :
    context (callerRaw WordHashCallerIR.restoreCode (queryRaw (callerRaw WordHashCallerIR.saveCode state))).store=context state.store :=
  WordHashInteriorKernels.restore_backed_context state.store

theorem restored_input_machine {width : Nat} (state : StackState width) :
    machine (callerRaw WordHashCallerIR.restoreCode (queryRaw (callerRaw WordHashCallerIR.saveCode state))).store=machine state.store :=
  WordHashInteriorKernels.restore_backed_machine state.store

theorem restored_input_replacement {width : Nat} (state : StackState width) :
    (callerRaw WordHashCallerIR.restoreCode (queryRaw (callerRaw WordHashCallerIR.saveCode state))).store.registers (.argument .live)=
      state.store.registers (.argument .live) := WordHashInteriorKernels.restore_backed_replacement state.store

theorem restored_overwrite_work {width : Nat} (state : StackState width) :
    (overwriteProfile (callerRaw WordHashCallerIR.restoreCode (queryRaw (callerRaw WordHashCallerIR.saveCode state)))).2=
      (WordHashWordOverwrite.execute (context state.store) (state.store.registers (.argument .live)) (machine state.store)).work+2 := by
  rw [overwrite_work,restored_input_context,restored_input_machine,restored_input_replacement]

theorem put_work_comparison {width : Nat} (state : StackState width) :
    (putStoredProfile state).2≤1024*(WordHashWordPut.execute (context state.store)
      (state.store.registers (.argument .live)) (machine state.store)).work := by
  let searched:=queryRaw (callerRaw WordHashCallerIR.saveCode state)
  let restored:=callerRaw WordHashCallerIR.restoreCode searched
  let inputs:=WordHashInteriorUnlinkCost.run putInputsCode restored
  let added:=WordHashInteriorUnlinkCost.execute (.wordCode WordHashWordInsert.code) inputs
  let changed:=overwriteRaw restored
  have hs : (callerProfile WordHashCallerIR.saveCode state).2≤76 := by
    have h:=caller_profile_bound WordHashCallerIR.saveCode state
    rw [WordHashCallerIR.transport_bounds.1] at h
    exact h
  have hr : (callerProfile WordHashCallerIR.restoreCode searched).2≤76 := by
    have h:=caller_profile_bound WordHashCallerIR.restoreCode searched
    rw [WordHashCallerIR.transport_bounds.2.1] at h
    exact h
  have hi : WordHashInteriorUnlinkCost.instructionWork (.wordCode WordHashWordInsert.code) inputs≤384 :=
    Nat.le_trans (WordHashInteriorStore.work_bound WordHashWordInsert.code _) (by decide)
  have hf : WordHashInteriorUnlinkCost.instructionWork (.wordCode (.assign .answerTag (.literal 1))) added=2 := rfl
  have hn : WordHashInteriorUnlinkCost.instructionWork (.wordCode (WordHashWordPut.finishCode false)) searched≤10 :=
    Nat.le_trans (WordHashInteriorStore.work_bound (WordHashWordPut.finishCode false) _) (by decide)
  have hy : WordHashInteriorUnlinkCost.instructionWork (.wordCode (WordHashWordPut.finishCode true)) changed≤10 :=
    Nat.le_trans (WordHashInteriorStore.work_bound (WordHashWordPut.finishCode true) _) (by decide)
  simp only [searched,restored,inputs,added,changed] at hr hi hf hn hy
  unfold putStoredProfile WordHashWordPut.execute
  dsimp only
  simp only [←caller_profile_erasure,←query_profile_erasure,←WordHashInteriorUnlinkCost.run_erasure,←overwrite_profile_erasure,
    backed_missing,backed_room,saved_query_work,restored_overwrite_work,put_inputs_work,WordHashWordProgram.test_work]
  split
  · split
    · dsimp only
      omega
    · dsimp only
      omega
  · dsimp only
    omega

-- Current scalar procedure input, consumed by an actual one-word port move.
-- Other Input fields are existing views and are not read by this program.
def replacementInput {width : Nat} (value : Word width) (state : StackState width) : WordHashCallerIngress.Input width :=
  ⟨word width 0,(WordHashFlatABI.view state.store).frame,state.store.heap,(machine state.store).packet,
    word width 0,value,word width 0⟩

def replacementCode : List WordHashCallerIngress.Instruction := [(.argument .live,.argument .capacity)]

def replacementRaw {width : Nat} (value : Word width) (state : StackState width) : StackState width :=
  {state with store:=WordHashCallerIngress.run (replacementInput value state) replacementCode state.store}

def replacementProfile {width : Nat} (value : Word width) (state : StackState width) : StackState width × Nat :=
  let out:=WordHashCallerIngress.charged (replacementInput value state) replacementCode state.store
  ({state with store:=out.1},out.2)

theorem replacement_erasure {width : Nat} (value : Word width) (state : StackState width) :
    replacementRaw value state=(replacementProfile value state).1 := by
  simp only [replacementRaw,replacementProfile,WordHashCallerIngress.run_erasure]

theorem replacement_store {width : Nat} (value : Word width) (state : StackState width) :
    (replacementRaw value state).store=WordHashFlatCaller.write state.store (.argument .live) value := rfl

theorem replacement_work {width : Nat} (value : Word width) (state : StackState width) : (replacementProfile value state).2=4 := rfl

def putValueRaw {width : Nat} (value : Word width) (state : StackState width) : StackState width :=
  putStoredRaw (replacementRaw value state)

def putValueProfile {width : Nat} (value : Word width) (state : StackState width) : StackState width × Nat :=
  let entered:=replacementProfile value state
  let out:=putStoredProfile entered.1
  (out.1,entered.2+out.2+2)

theorem put_value_erasure {width : Nat} (value : Word width) (state : StackState width) :
    putValueRaw value state=(putValueProfile value state).1 := by
  simp only [putValueRaw,putValueProfile,←replacement_erasure,←put_stored_profile_erasure]

theorem put_value_store {width : Nat} (value : Word width) (state : StackState width) :
    (putValueRaw value state).store=WordHashInteriorKernels.put value state.store := by
  rw [putValueRaw,put_stored_store,replacement_store]
  rfl

theorem put_value_words {width : Nat} (value : Word width) (state : StackState width) :
    (putValueRaw value state).words=state.words := by
  rw [putValueRaw,put_stored_words]
  rfl

theorem put_value_work {width : Nat} (value : Word width) (state : StackState width) :
    (putValueProfile value state).2≤1024*(WordHashWordPut.execute (context state.store) value (machine state.store)).work+6 := by
  have h:=put_work_comparison (replacementRaw value state)
  simp only [replacement_store,WordHashInteriorStore.context_write_argument,WordHashInteriorStore.machine_write_argument] at h
  change (putStoredProfile (replacementRaw value state)).2≤1024*(WordHashWordPut.execute (context state.store) value (machine state.store)).work at h
  unfold putValueProfile
  dsimp only
  rw [←replacement_erasure,replacement_work]
  omega
end DynamicLexBFS.WordHashInteriorKernelCost
