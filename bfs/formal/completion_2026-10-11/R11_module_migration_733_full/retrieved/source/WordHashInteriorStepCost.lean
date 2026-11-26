module
public import WordHashInteriorCoreCost
public import WordHashInteriorProducer
public import WordHashInteriorPreparation
public import WordHashInteriorLifecycle

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorStepCost
open WordHashLookupPacket
open WordHashInteriorUnlinkCost (StackState)
open WordHashCallerIR (Location)

-- Static programs over the finite caller register inventory. Restoring a
-- register pops its actual word from the returned stack into a scratch word,
-- then executes the write. Neither procedure copies or restores a heap.
def saveCode : List Location → List WordHashInteriorUnlinkCost.Instruction
  | [] => []
  | location::rest => saveCode rest++[.push (.register location)]

def restoreCode : List Location → List WordHashInteriorUnlinkCost.Instruction
  | [] => []
  | location::rest => .pop .address::.write location (.saved .address)::restoreCode rest

theorem run_append {width : Nat} (first second : List WordHashInteriorUnlinkCost.Instruction) (state : StackState width) :
    WordHashInteriorUnlinkCost.run (first++second) state=
      WordHashInteriorUnlinkCost.run second (WordHashInteriorUnlinkCost.run first state) := by
  induction first generalizing state with
  | nil => rfl
  | cons head rest ih => simp only [List.cons_append,WordHashInteriorUnlinkCost.run,ih]

theorem save_output {width : Nat} (locations : List Location) (state : StackState width) :
    WordHashInteriorUnlinkCost.run (saveCode locations) state={state with words:=locations.map state.store.registers++state.words} := by
  induction locations with
  | nil => rfl
  | cons location rest ih =>
    rw [saveCode,run_append,ih]
    rfl

theorem restore_output {width : Nat} (locations : List Location) (state : StackState width)
    (original : WordHashCallerLayout.Registers width) (suffix : List (Word width))
    (hs : state.words=locations.map original++suffix) :
    let out:=WordHashInteriorUnlinkCost.run (restoreCode locations) state
    (∀ location,out.store.registers location=if location∈locations then original location else state.store.registers location) ∧
      out.store.heap=state.store.heap ∧ out.words=suffix := by
  induction locations generalizing state with
  | nil =>
    dsimp only [restoreCode,WordHashInteriorUnlinkCost.run]
    refine ⟨?_,rfl,?_⟩
    · intro location;simp
    · simpa only [List.map_nil,List.nil_append] using hs
  | cons location rest ih =>
    let next:=WordHashInteriorUnlinkCost.execute (.write location (.saved .address))
      (WordHashInteriorUnlinkCost.execute (.pop .address) state)
    have hn : next.words=rest.map original++suffix := by
      simp [next,WordHashInteriorUnlinkCost.execute,hs,WordHashInteriorUnlinkCost.read,
        WordHashInteriorUnlinkCost.savedGet,WordHashInteriorUnlinkCost.savedPut]
    have hw : next.store=WordHashFlatCaller.write state.store location (original location) := by
      simp [next,WordHashInteriorUnlinkCost.execute,hs,WordHashInteriorUnlinkCost.read,
        WordHashInteriorUnlinkCost.savedGet,WordHashInteriorUnlinkCost.savedPut]
    have hr:=ih next hn
    change (∀ target,(WordHashInteriorUnlinkCost.run (restoreCode rest) next).store.registers target=
      if target∈location::rest then original target else state.store.registers target) ∧
      (WordHashInteriorUnlinkCost.run (restoreCode rest) next).store.heap=state.store.heap ∧
      (WordHashInteriorUnlinkCost.run (restoreCode rest) next).words=suffix
    refine ⟨?_,?_,hr.2.2⟩
    · intro target
      rw [hr.1,hw]
      simp only [WordHashFlatCaller.write,WordHashCallerLayout.write,List.mem_cons]
      by_cases he : target=location <;> by_cases hm : target∈rest <;> simp_all
    · rw [hr.2.1,hw];rfl

theorem bound_append (first second : List WordHashInteriorUnlinkCost.Instruction) :
    WordHashInteriorUnlinkCost.bound (first++second)+1=WordHashInteriorUnlinkCost.bound first+WordHashInteriorUnlinkCost.bound second := by
  induction first with
  | nil => simp only [List.nil_append,WordHashInteriorUnlinkCost.bound];omega
  | cons head rest ih => simp only [List.cons_append,WordHashInteriorUnlinkCost.bound];omega

theorem save_bound (locations : List Location) : WordHashInteriorUnlinkCost.bound (saveCode locations)=4*locations.length+1 := by
  induction locations with
  | nil => rfl
  | cons head rest ih =>
    have h:=bound_append (saveCode rest) [.push (.register head)]
    simp only [WordHashInteriorUnlinkCost.bound,WordHashInteriorUnlinkCost.instructionBound,ih] at h
    simp only [saveCode,List.length_cons]
    omega

theorem restore_bound (locations : List Location) : WordHashInteriorUnlinkCost.bound (restoreCode locations)=9*locations.length+1 := by
  induction locations with
  | nil => rfl
  | cons head rest ih =>
    simp only [restoreCode,WordHashInteriorUnlinkCost.bound,WordHashInteriorUnlinkCost.instructionBound,ih,List.length_cons]
    omega

theorem restore_complete {width : Nat} (state : StackState width) (original : WordHashCallerLayout.Registers width)
    (suffix : List (Word width)) (hs : state.words=WordHashCallerLayout.locations.map original++suffix) :
    let out:=WordHashInteriorUnlinkCost.run (restoreCode WordHashCallerLayout.locations) state
    out.store.registers=original ∧ out.words=suffix ∧ out.store.heap=state.store.heap := by
  have h:=restore_output WordHashCallerLayout.locations state original suffix hs
  refine ⟨funext (fun location=>?_),h.2.2,h.2.1⟩
  exact (h.1 location).trans (ite_eq_left (WordHashCallerLayout.locations_complete location))

theorem save_work {width : Nat} (state : StackState width) :
    (WordHashInteriorUnlinkCost.charged (saveCode WordHashCallerLayout.locations) state).2≤317 := by
  have h:=WordHashInteriorUnlinkCost.work_bound (saveCode WordHashCallerLayout.locations) state
  rw [save_bound,WordHashCallerLayout.location_count] at h
  exact h

theorem restore_work {width : Nat} (state : StackState width) :
    (WordHashInteriorUnlinkCost.charged (restoreCode WordHashCallerLayout.locations) state).2≤712 := by
  have h:=WordHashInteriorUnlinkCost.work_bound (restoreCode WordHashCallerLayout.locations) state
  rw [restore_bound,WordHashCallerLayout.location_count] at h
  exact h

def protectedCoreRaw {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (state : StackState width) :=
  let pushed:=WordHashInteriorUnlinkCost.run (saveCode WordHashCallerLayout.locations) state
  let called:=WordHashInteriorCoreCost.executeRaw limit frame heap scratch edit pushed
  (WordHashInteriorUnlinkCost.run (restoreCode WordHashCallerLayout.locations) called.1,called.2)

def protectedCoreProfile {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (state : StackState width) :=
  let pushed:=WordHashInteriorUnlinkCost.charged (saveCode WordHashCallerLayout.locations) state
  let called:=WordHashInteriorCoreCost.executeProfile limit frame heap scratch edit pushed.1
  let restored:=WordHashInteriorUnlinkCost.charged (restoreCode WordHashCallerLayout.locations) called.1.1
  ((restored.1,called.1.2),pushed.2+called.2+restored.2+2)

theorem protected_core_erasure {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (state : StackState width) :
    protectedCoreRaw limit frame heap scratch edit state=(protectedCoreProfile limit frame heap scratch edit state).1 := by
  simp only [protectedCoreRaw,protectedCoreProfile,←WordHashInteriorUnlinkCost.run_erasure,←WordHashInteriorCoreCost.execute_erasure]

theorem protected_core_output {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (state : StackState width) :
    let out:=protectedCoreRaw limit frame heap scratch edit state
    out.1.store.registers=state.store.registers ∧ out.1.words=state.words ∧
      out.1.store.heap=(WordHashInteriorCoreCost.executeRaw limit frame heap scratch edit
        (WordHashInteriorUnlinkCost.run (saveCode WordHashCallerLayout.locations) state)).1.store.heap := by
  let pushed:=WordHashInteriorUnlinkCost.run (saveCode WordHashCallerLayout.locations) state
  let called:=WordHashInteriorCoreCost.executeRaw limit frame heap scratch edit pushed
  have hs : called.1.words=WordHashCallerLayout.locations.map state.store.registers++state.words :=
    (WordHashInteriorCoreCost.execute_words limit frame heap scratch edit pushed).trans
      (congrArg StackState.words (save_output WordHashCallerLayout.locations state))
  exact restore_complete called.1 state.store.registers state.words hs


theorem protected_core_result {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (state : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (protectedCoreRaw limit frame heap scratch edit state).2=WordHashInteriorCore.execute limit frame heap scratch edit :=
  WordHashInteriorCoreCost.execute_result limit frame heap scratch edit _ hw hb

theorem protected_core_work {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (state : StackState width) (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (protectedCoreProfile limit frame heap scratch edit state).2≤
      8192*(WordHashABIResidentCore.execute limit frame heap scratch edit).work+1031 := by
  let pushed:=WordHashInteriorUnlinkCost.run (saveCode WordHashCallerLayout.locations) state
  let called:=WordHashInteriorCoreCost.executeRaw limit frame heap scratch edit pushed
  have hs:=save_work state
  have hc:=WordHashInteriorCoreCost.execute_work limit frame heap scratch edit pushed hw hb
  have hr:=restore_work called.1
  unfold protectedCoreProfile
  simp only [←WordHashInteriorUnlinkCost.run_erasure,←WordHashInteriorCoreCost.execute_erasure]
  simp only [called,pushed] at hc hr
  omega

-- Live-heap consistency is derived along the executed callees; it is not an
-- input contract supplied for a future state.
open WordHashInteriorControlCost (observation dualRaw eraseRaw eraseBothRaw transferRaw batchRaw scheduledPutRaw scheduledEraseRaw)

theorem machine_heap {width : Nat} (state : WordHashFlatCaller.Store width) :
    (WordHashInteriorStore.machine state).memory=state.heap := rfl

theorem observation_heap {width : Nat} (state : StackState width) : (observation state).1.memory=state.store.heap := rfl

theorem erase_inside_heap {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (destination : Bool)
    (scratch : Packet width) (state : StackState width) :
    (WordHashInteriorEraseCost.insideRaw limit frame destination scratch state).2.memory=
      (WordHashInteriorEraseCost.insideRaw limit frame destination scratch state).1.store.heap := by
  unfold WordHashInteriorEraseCost.insideRaw
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem erase_heap {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) (state : StackState width) :
    (eraseRaw limit frame destination bank scratch key state).2.memory=
      (eraseRaw limit frame destination bank scratch key state).1.store.heap := by
  unfold WordHashInteriorControlCost.eraseRaw WordHashInteriorEraseCost.eraseRaw
  exact erase_inside_heap limit _ destination scratch _

theorem dual_heap {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width)
    (bank : WordHashHeapMigration.State width) (scratch : Packet width) (key value : Word width) (state : StackState width) :
    (dualRaw limit frame bank scratch key value state).2.state.memory=
      (dualRaw limit frame bank scratch key value state).1.store.heap := by
  unfold dualRaw
  dsimp only
  split
  · exact observation_heap _
  · exact erase_heap limit frame false _ scratch key _

theorem erase_both_heap {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width)
    (bank : WordHashHeapMigration.State width) (scratch : Packet width) (key : Word width) (state : StackState width) :
    (eraseBothRaw limit frame bank scratch key state).2.state.memory=
      (eraseBothRaw limit frame bank scratch key state).1.store.heap := by
  unfold eraseBothRaw
  exact erase_heap limit frame true _ scratch key _

theorem transfer_heap {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width)
    (bank : WordHashHeapMigration.State width) (scratch : Packet width) (state : StackState width) :
    (transferRaw limit frame bank scratch state).2.state.memory=
      (transferRaw limit frame bank scratch state).1.store.heap := by
  unfold transferRaw
  generalize hloaded : WordHashInteriorControlCost.loadRaw limit frame bank scratch state=loaded
  dsimp only
  split
  · exact machine_heap loaded.store
  · exact dual_heap limit frame _ scratch _ _ _

theorem batch_heap {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (remaining : Word width)
    (bank : WordHashHeapMigration.State width) (scratch : Packet width) (state : StackState width)
    (hmem : bank.memory=state.store.heap) :
    (batchRaw limit frame remaining bank scratch state).2.state.memory=
      (batchRaw limit frame remaining bank scratch state).1.store.heap := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining bank state with
  | ind n ih =>
    subst n
    rw [batchRaw]
    by_cases hz : remaining.val=0
    · simp only [hz,dite_true]
      exact hmem
    · simp only [hz,dite_false]
      by_cases ho : bank.oldCount.val=0
      · simp only [ho,ite_true]
        exact hmem
      · simp only [ho,ite_false]
        have hd : (word width (remaining.val-1)).val<remaining.val := by
          rw [word_value width _ (by have h:=remaining.isLt;omega)];omega
        exact ih _ hd _ _ _ (transfer_heap limit frame bank scratch state) rfl

theorem scheduled_put_heap {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width)
    (bank : WordHashHeapMigration.State width) (scratch : Packet width) (key value : Word width) (state : StackState width) :
    (scheduledPutRaw limit frame bank scratch key value state).2.state.memory=
      (scheduledPutRaw limit frame bank scratch key value state).1.store.heap := by
  unfold scheduledPutRaw
  dsimp only
  split
  · exact batch_heap limit frame (word width 4) _ scratch _ (dual_heap limit frame bank scratch key value state)
  · exact dual_heap limit frame bank scratch key value state

theorem scheduled_erase_heap {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width)
    (bank : WordHashHeapMigration.State width) (scratch : Packet width) (key : Word width) (state : StackState width) :
    (scheduledEraseRaw limit frame bank scratch key state).2.state.memory=
      (scheduledEraseRaw limit frame bank scratch key state).1.store.heap := by
  unfold scheduledEraseRaw
  exact batch_heap limit frame (word width 4) _ scratch _ (erase_both_heap limit frame bank scratch key state)

theorem migrating_heap {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (state : StackState width) :
    (WordHashInteriorCoreCost.migratingRaw limit frame heap scratch edit state).2.state.memory=
      (WordHashInteriorCoreCost.migratingRaw limit frame heap scratch edit state).1.store.heap := by
  cases edit with
  | put key value => exact scheduled_put_heap limit frame _ scratch key value state
  | erase key => exact scheduled_erase_heap limit frame _ scratch key state

theorem value_heap {width : Nat} (state : StackState width) (bank : WordHashHeapPut.State width)
    (h : WordHashInteriorControl.value (observation state)=some bank) : bank.memory=state.store.heap := by
  unfold WordHashInteriorControl.value at h
  split at h
  · cases h
  · cases h
    rfl

theorem core_heap {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (state : StackState width) :
    (WordHashInteriorCoreCost.executeRaw limit frame heap scratch edit state).2.heap=
      (WordHashInteriorCoreCost.executeRaw limit frame heap scratch edit state).1.store.heap := by
  cases edit <;> simp only [WordHashInteriorCoreCost.executeRaw]
  all_goals split
  · rw [WordHashInteriorFrame.normalize_heap,WordHashInteriorFrame.dual_heap]
    exact migrating_heap limit _ heap scratch _ _
  · split
    · rw [WordHashInteriorFrame.single_heap]
      try rfl
    · rename_i bank hbank
      rw [WordHashInteriorFrame.single_heap]
      exact value_heap _ bank hbank
  · rw [WordHashInteriorFrame.normalize_heap,WordHashInteriorFrame.dual_heap]
    exact migrating_heap limit _ heap scratch _ _
  · rw [WordHashInteriorFrame.single_heap]
    exact erase_heap limit _ false _ scratch _ _

theorem protected_core_heap {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (state : StackState width) :
    (protectedCoreRaw limit frame heap scratch edit state).2.heap=
      (protectedCoreRaw limit frame heap scratch edit state).1.store.heap := by
  have hp:=protected_core_output limit frame heap scratch edit state
  have hc:=core_heap limit frame heap scratch edit (WordHashInteriorUnlinkCost.run (saveCode WordHashCallerLayout.locations) state)
  exact hc.trans hp.2.2.symm

def enterRaw {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (state : StackState width) : StackState width :=
  let input:=WordHashMaterializedSetup.source limit frame heap scratch (word width 0) raw (word width 0)
  {state with store:=WordHashCallerIngress.run input WordHashCallerIngress.program ⟨state.store.registers,heap⟩}

theorem enter_store {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (state : StackState width) :
    (enterRaw limit frame heap scratch raw state).store=WordHashMaterializedSetup.registers limit frame heap scratch (word width 0) raw (word width 0) :=
  WordHashInteriorBankCost.initialize_all_equal _ state.store.registers

theorem caller_store {width : Nat} (code : WordHashCallerIR.Code) (state : StackState width) :
    (WordHashInteriorKernelCost.callerRaw code state).store=WordHashFlatCaller.run code state.store := rfl

theorem store_ext {width : Nat} (left right : WordHashFlatCaller.Store width)
    (hr : left.registers=right.registers) (hh : left.heap=right.heap) : left=right := by
  cases left
  cases right
  cases hr
  cases hh
  rfl

theorem protected_core_store {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (state : StackState width) :
    (protectedCoreRaw limit frame heap scratch edit state).1.store=
      {state.store with heap:=(protectedCoreRaw limit frame heap scratch edit state).2.heap} := by
  have hr:=protected_core_output limit frame heap scratch edit state
  have hh:=protected_core_heap limit frame heap scratch edit state
  exact store_ext _ _ hr.1 hh.symm

def outputRaw {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (out : WordHashErasedResidentCore.Outcome width) (state : StackState width) : StackState width :=
  {state with store:=WordHashCallerIngress.run (WordHashInteriorStep.outputSource limit scratch raw out) WordHashCallerIngress.returnProgram state.store}

def finishRaw {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (out : WordHashErasedResidentCore.Outcome width) (state : StackState width) : StackState width :=
  WordHashInteriorKernelCost.callerRaw WordHashCallerIR.commitCode (outputRaw limit scratch raw out state)

theorem finish_core_store {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (state : StackState width) :
    (finishRaw limit scratch raw (protectedCoreRaw limit frame heap scratch edit state).2
      (protectedCoreRaw limit frame heap scratch edit state).1).store=
      WordHashFlatCaller.run WordHashCallerIR.commitCode
        (WordHashInteriorStep.outputRegisters limit scratch raw state.store (protectedCoreRaw limit frame heap scratch edit state).2) := by
  simp only [finishRaw,caller_store,outputRaw,protected_core_store,WordHashInteriorStep.outputRegisters]

def outcome {width : Nat} (state : StackState width) (accepted : Bool) : WordHashErasedResidentCore.Outcome width :=
  ⟨(WordHashFlatCaller.decode state.store).active.frame,state.store.heap,accepted⟩

def executeRaw {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (state : StackState width) : StackState width × WordHashErasedResidentCore.Outcome width :=
  let incoming:=enterRaw limit frame heap scratch raw state
  let saved:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.saveCode incoming
  let made:=WordHashInteriorProducer.produceRaw heap (WordHashFlatCaller.decode saved.store).active.frame raw saved
  let prepared:=WordHashInteriorPreparation.raw limit heap (WordHashFlatCaller.decode saved.store).active.frame (made.2.map Prod.snd) made.1
  let normalized:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.normalizeCode prepared.1
  let born:=WordHashInteriorLifecycle.birthRaw (WordHashFlatCaller.decode normalized.store).active.frame prepared.2 normalized
  match prepared.2 with
  | none =>
    let restored:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.restoreCode born.1
    (restored,outcome restored false)
  | some next =>
    let installed:=WordHashInteriorLifecycle.installRaw next made.2 born.2 born.1
    let called:=protectedCoreRaw limit installed.2 heap scratch edit installed.1
    let committed:=finishRaw limit scratch raw called.2 called.1
    (committed,outcome committed called.2.accepted)

theorem execute_result {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (state : StackState width)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (executeRaw limit frame heap scratch edit raw state).2=WordHashInteriorStep.execute limit frame heap scratch edit raw := by
  unfold executeRaw WordHashInteriorStep.execute WordHashInteriorStep.result
  rw [←enter_store limit frame heap scratch raw state]
  generalize he : enterRaw limit frame heap scratch raw state=incoming
  dsimp only
  rw [←caller_store WordHashCallerIR.saveCode incoming]
  generalize hs : WordHashInteriorKernelCost.callerRaw WordHashCallerIR.saveCode incoming=saved
  simp only [WordHashInteriorProducer.produce_result,WordHashInteriorPreparation.result]
  have hstore:=caller_store WordHashCallerIR.normalizeCode
    (WordHashInteriorPreparation.raw limit heap (WordHashFlatCaller.decode saved.store).active.frame
      ((WordHashErasedProducer.produce heap (WordHashFlatCaller.decode saved.store).active.frame raw).map Prod.snd)
      (WordHashInteriorProducer.produceRaw heap (WordHashFlatCaller.decode saved.store).active.frame raw saved).1).1
  rw [WordHashInteriorPreparation.store,WordHashInteriorProducer.produce_store] at hstore
  rw [←hstore]
  generalize hn : WordHashInteriorKernelCost.callerRaw WordHashCallerIR.normalizeCode
    (WordHashInteriorPreparation.raw limit heap (WordHashFlatCaller.decode saved.store).active.frame
      ((WordHashErasedProducer.produce heap (WordHashFlatCaller.decode saved.store).active.frame raw).map Prod.snd)
      (WordHashInteriorProducer.produceRaw heap (WordHashFlatCaller.decode saved.store).active.frame raw saved).1).1=normalized
  simp only [outcome,finish_core_store,WordHashInteriorLifecycle.install_result,WordHashInteriorLifecycle.birth_result]
  simp (disch:=assumption) only [protected_core_result]
  split <;> simp_all only [caller_store,WordHashInteriorLifecycle.install_store,WordHashInteriorLifecycle.birth_store] <;> rfl


theorem enter_words {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (state : StackState width) : (enterRaw limit frame heap scratch raw state).words=state.words := rfl

theorem caller_words {width : Nat} (code : WordHashCallerIR.Code) (state : StackState width) :
    (WordHashInteriorKernelCost.callerRaw code state).words=state.words := rfl

theorem finish_words {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (out : WordHashErasedResidentCore.Outcome width) (state : StackState width) : (finishRaw limit scratch raw out state).words=state.words := rfl

theorem protected_core_words {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (state : StackState width) :
    (protectedCoreRaw limit frame heap scratch edit state).1.words=state.words := (protected_core_output limit frame heap scratch edit state).2.1

theorem execute_words {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (state : StackState width) :
    (executeRaw limit frame heap scratch edit raw state).1.words=state.words := by
  unfold executeRaw
  dsimp only
  split <;> simp only [finish_words,protected_core_words,caller_words,WordHashInteriorLifecycle.install_words,WordHashInteriorLifecycle.birth_words,WordHashInteriorPreparation.words,WordHashInteriorProducer.produce_words,enter_words]

def enterProfile {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (state : StackState width) : StackState width × Nat :=
  let input:=WordHashMaterializedSetup.source limit frame heap scratch (word width 0) raw (word width 0)
  let loaded:=WordHashCallerIngress.charged input WordHashCallerIngress.program ⟨state.store.registers,heap⟩
  ({state with store:=loaded.1},loaded.2)

theorem enter_erasure {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (state : StackState width) :
    enterRaw limit frame heap scratch raw state=(enterProfile limit frame heap scratch raw state).1 := by
  simp only [enterRaw,enterProfile,←WordHashCallerIngress.run_erasure]

theorem enter_work {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (state : StackState width) :
    (enterProfile limit frame heap scratch raw state).2=238 :=
  WordHashCallerIngress.initialize_work _ _

def outputProfile {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (out : WordHashErasedResidentCore.Outcome width) (state : StackState width) : StackState width × Nat :=
  let written:=WordHashCallerIngress.charged (WordHashInteriorStep.outputSource limit scratch raw out)
    WordHashCallerIngress.returnProgram state.store
  ({state with store:=written.1},written.2)

theorem output_erasure {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (out : WordHashErasedResidentCore.Outcome width) (state : StackState width) :
    outputRaw limit scratch raw out state=(outputProfile limit scratch raw out state).1 := by
  simp only [outputRaw,outputProfile,←WordHashCallerIngress.run_erasure]

theorem output_work {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (out : WordHashErasedResidentCore.Outcome width) (state : StackState width) :
    (outputProfile limit scratch raw out state).2=46 := WordHashCallerIngress.return_work _ _

def finishProfile {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (out : WordHashErasedResidentCore.Outcome width) (state : StackState width) : StackState width × Nat :=
  let written:=outputProfile limit scratch raw out state
  let committed:=WordHashInteriorKernelCost.callerProfile WordHashCallerIR.commitCode written.1
  (committed.1,written.2+committed.2+1)

theorem finish_erasure {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (out : WordHashErasedResidentCore.Outcome width) (state : StackState width) :
    finishRaw limit scratch raw out state=(finishProfile limit scratch raw out state).1 := by
  simp only [finishRaw,finishProfile,←output_erasure,←WordHashInteriorKernelCost.caller_profile_erasure]

theorem finish_work {width : Nat} (limit : Word width) (scratch : Packet width) (raw : Word width)
    (out : WordHashErasedResidentCore.Outcome width) (state : StackState width) :
    (finishProfile limit scratch raw out state).2≤125 := by
  have hc : ∀ s : StackState width,(WordHashInteriorKernelCost.callerProfile WordHashCallerIR.commitCode s).2≤78 := by
    intro s
    exact WordHashInteriorKernelCost.caller_profile_bound WordHashCallerIR.commitCode s
  unfold finishProfile
  dsimp only
  rw [output_work]
  have h:=hc (outputProfile limit scratch raw out state).1
  omega

def executeProfile {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (state : StackState width) :
    (StackState width × WordHashErasedResidentCore.Outcome width) × Nat :=
  let incoming:=enterProfile limit frame heap scratch raw state
  let saved:=WordHashInteriorKernelCost.callerProfile WordHashCallerIR.saveCode incoming.1
  let made:=WordHashInteriorProducer.produceProfile heap (WordHashFlatCaller.decode saved.1.store).active.frame raw saved.1
  let prepared:=WordHashInteriorPreparation.profile limit heap (WordHashFlatCaller.decode saved.1.store).active.frame (made.1.2.map Prod.snd) made.1.1
  let normalized:=WordHashInteriorKernelCost.callerProfile WordHashCallerIR.normalizeCode prepared.1.1
  let born:=WordHashInteriorLifecycle.birthProfile (WordHashFlatCaller.decode normalized.1.store).active.frame prepared.1.2 normalized.1
  let common:=incoming.2+saved.2+made.2+prepared.2+normalized.2+born.2
  match prepared.1.2 with
  | none =>
    let restored:=WordHashInteriorKernelCost.callerProfile WordHashCallerIR.restoreCode born.1.1
    ((restored.1,outcome restored.1 false),common+restored.2+8)
  | some next =>
    let installed:=WordHashInteriorLifecycle.installProfile next made.1.2 born.1.2 born.1.1
    let called:=protectedCoreProfile limit installed.1.2 heap scratch edit installed.1.1
    let committed:=finishProfile limit scratch raw called.1.2 called.1.1
    ((committed.1,outcome committed.1 called.1.2.accepted),common+installed.2+called.2+committed.2+10)

theorem execute_erasure {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (state : StackState width) :
    executeRaw limit frame heap scratch edit raw state=(executeProfile limit frame heap scratch edit raw state).1 := by
  unfold executeRaw executeProfile
  rw [enter_erasure]
  generalize hi : enterProfile limit frame heap scratch raw state=incoming
  try dsimp only
  rw [WordHashInteriorKernelCost.caller_profile_erasure WordHashCallerIR.saveCode incoming.1]
  generalize hs : WordHashInteriorKernelCost.callerProfile WordHashCallerIR.saveCode incoming.1=saved
  try dsimp only
  rw [WordHashInteriorProducer.produce_erasure heap (WordHashFlatCaller.decode saved.1.store).active.frame raw saved.1]
  generalize hm : WordHashInteriorProducer.produceProfile heap (WordHashFlatCaller.decode saved.1.store).active.frame raw saved.1=made
  try dsimp only
  rw [WordHashInteriorPreparation.erasure limit heap (WordHashFlatCaller.decode saved.1.store).active.frame (made.1.2.map Prod.snd) made.1.1]
  generalize hp : WordHashInteriorPreparation.profile limit heap (WordHashFlatCaller.decode saved.1.store).active.frame (made.1.2.map Prod.snd) made.1.1=prepared
  try dsimp only
  rw [WordHashInteriorKernelCost.caller_profile_erasure WordHashCallerIR.normalizeCode prepared.1.1]
  generalize hn : WordHashInteriorKernelCost.callerProfile WordHashCallerIR.normalizeCode prepared.1.1=normalized
  try dsimp only
  rw [WordHashInteriorLifecycle.birth_erasure]
  generalize hb : WordHashInteriorLifecycle.birthProfile (WordHashFlatCaller.decode normalized.1.store).active.frame prepared.1.2 normalized.1=born
  try dsimp only
  split
  · simp only [WordHashInteriorKernelCost.caller_profile_erasure]
  · rename_i next hnext
    rw [WordHashInteriorLifecycle.install_erasure]
    generalize hx : WordHashInteriorLifecycle.installProfile next made.1.2 born.1.2 born.1.1=installed
    try dsimp only
    rw [protected_core_erasure]
    generalize hc : protectedCoreProfile limit installed.1.2 heap scratch edit installed.1.1=called
    try dsimp only
    rw [finish_erasure]

theorem saved_frame {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (state : StackState width) :
    (WordHashFlatCaller.decode (WordHashInteriorKernelCost.callerRaw WordHashCallerIR.saveCode
      (enterRaw limit frame heap scratch raw state)).store).active.frame=frame := by
  simp only [caller_store,enter_store,WordHashFlatCaller.run_refinement,WordHashCallerIR.save_output,
    WordHashMaterializedSetup.registers,WordHashCallerIngress.initialized,WordHashMaterializedSetup.source,
    WordHashCallerSetup.initial,WordHashABICallSetup.initial]

theorem normalized_frame {width : Nat} (state : StackState width) :
    (WordHashFlatCaller.decode (WordHashInteriorKernelCost.callerRaw WordHashCallerIR.normalizeCode state).store).active.frame=
      WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode
        (WordHashFlatCaller.decode state.store).active.frame := by
  simp only [caller_store,WordHashFlatCaller.run_refinement,WordHashCallerIR.normalize_output]

theorem execute_work_additive {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (state : StackState width)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (executeProfile limit frame heap scratch edit raw state).2≤
      8192*(WordHashABIResidentStep.execute limit frame heap scratch edit raw).work+1600 := by
  let incoming:=enterRaw limit frame heap scratch raw state
  let saved:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.saveCode incoming
  let produced:=(WordHashInteriorProducer.produceRaw heap frame raw saved).1
  let made:=WordHashResidentProducer.produce heap frame raw
  let prepared:=WordHashResidentPreparation.prepare limit heap frame (made.1.map Prod.snd)
  let prepped:=(WordHashInteriorPreparation.raw limit heap frame (made.1.map Prod.snd) produced).1
  let normalized:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.normalizeCode prepped
  let born:=WordHashABIResidentStep.birthLane
    (WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame) prepared.1
  let birthed:=(WordHashInteriorLifecycle.birthRaw
    (WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame) prepared.1 normalized).1
  have hy:=WordHashInteriorLifecycle.birth_comparison
    (WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame) prepared.1 normalized
  have hi:=enter_work limit frame heap scratch raw state
  have hs : (WordHashInteriorKernelCost.callerProfile WordHashCallerIR.saveCode incoming).2≤76 :=
    WordHashInteriorKernelCost.caller_profile_bound WordHashCallerIR.saveCode incoming
  have hp:=WordHashInteriorProducer.produce_work heap frame raw saved
  have hq:=WordHashInteriorPreparation.work_comparison limit heap frame (made.1.map Prod.snd) produced
  have hn : (WordHashInteriorKernelCost.callerProfile WordHashCallerIR.normalizeCode prepped).2≤48 := by
    have h:=WordHashInteriorKernelCost.caller_profile_bound WordHashCallerIR.normalizeCode prepped
    rw [WordHashCallerIR.normalize_bound] at h
    exact h
  have hr : (WordHashInteriorKernelCost.callerProfile WordHashCallerIR.restoreCode birthed).2≤76 :=
    WordHashInteriorKernelCost.caller_profile_bound WordHashCallerIR.restoreCode birthed
  unfold executeProfile WordHashABIResidentStep.execute
  dsimp only
  simp only [←enter_erasure,←WordHashInteriorKernelCost.caller_profile_erasure,←WordHashInteriorProducer.produce_erasure,←WordHashInteriorPreparation.erasure,
    WordHashInteriorProducer.produce_result,WordHashErasedProducer.produce_erasure,
    WordHashInteriorPreparation.result,WordHashErasedPreparation.prepare_erasure,
    WordHashInteriorPreparation.store,WordHashInteriorProducer.produce_store,saved_frame,normalized_frame,
    ←WordHashErasedResidentIR.run_erasure,←protected_core_erasure,←WordHashInteriorLifecycle.birth_erasure,←WordHashInteriorLifecycle.install_erasure,
    WordHashInteriorLifecycle.birth_result,WordHashErasedResidentStep.birth_erasure,WordHashInteriorLifecycle.install_result,WordHashErasedResidentStep.install_erasure]
  split
  · simp only [birthed,normalized,prepped,produced,prepared,made,saved,incoming] at hs hn hr hp hq hy
    simp_all only []
    try dsimp only
    omega
  · rename_i next hnext
    let installed:=WordHashABIResidentStep.install next made.1 born.1
    let installState:=(WordHashInteriorLifecycle.installRaw next made.1 born.1 birthed).1
    let called:=protectedCoreRaw limit installed.1 heap scratch edit installState
    have hz:=WordHashInteriorLifecycle.install_comparison next made.1 born.1 birthed
    have hc:=protected_core_work limit installed.1 heap scratch edit installState hw hb
    have hf:=finish_work limit scratch raw called.2 called.1
    simp only [called,installState,installed,born,prepared,made,birthed,normalized,prepped,produced,saved,incoming] at hs hn hc hf hp hq hy hz
    simp_all only []
    try dsimp only
    omega

theorem reference_minimum {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) :
    1≤(WordHashABIResidentStep.execute limit frame heap scratch edit raw).work := by
  unfold WordHashABIResidentStep.execute
  dsimp only
  split <;> dsimp only <;> omega

theorem execute_work {width : Nat} (limit : Word width) (frame : WordHashFlatControl.Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (state : StackState width)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) :
    (executeProfile limit frame heap scratch edit raw state).2≤
      16384*(WordHashABIResidentStep.execute limit frame heap scratch edit raw).work := by
  have h:=execute_work_additive limit frame heap scratch edit raw state hw hb
  have hm:=reference_minimum limit frame heap scratch edit raw
  omega

end DynamicLexBFS.WordHashInteriorStepCost
