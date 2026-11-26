module
public import WordHashPhysicalPreparation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalLifecycle
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)

theorem load_registers {width : Nat} (current prepared : Frame width) (left right : WordHashFlatCaller.Store width)
    (h : left.registers=right.registers) :
    (WordHashInteriorLifecycle.load current prepared left).registers=(WordHashInteriorLifecycle.load current prepared right).registers := by
  simp only [WordHashInteriorLifecycle.load,WordHashFlatCaller.write,h]

theorem birth_test_equal {width : Nat} (condition : WordHashInteriorLifecycle.Test) (left right : WordHashFlatCaller.Store width)
    (h : left.registers=right.registers) : WordHashInteriorLifecycle.test left condition=WordHashInteriorLifecycle.test right condition := by
  cases condition <;> simp only [WordHashInteriorLifecycle.test,h]

theorem birth_choose_equal {width : Nat} (left right : WordHashFlatCaller.Store width) (h : left.registers=right.registers) :
    WordHashInteriorLifecycle.choose left=WordHashInteriorLifecycle.choose right := by
  simp only [WordHashInteriorLifecycle.choose,birth_test_equal _ left right h]

def birthInner {width : Nat} (current prepared : Frame width) (physical : State width) : State width × Option Bool :=
  let loaded:={physical with store:=WordHashInteriorLifecycle.load current prepared physical.store}
  (loaded,WordHashInteriorLifecycle.choose loaded.store)

theorem birth_inner_refines {width : Nat} (base capacity : Nat) (current prepared : Frame width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) :
    Rep base capacity (WordHashInteriorLifecycle.birthInnerRaw current prepared stack).1 (birthInner current prepared physical).1 ∧
      (birthInner current prepared physical).2=(WordHashInteriorLifecycle.birthInnerRaw current prepared stack).2 := by
  exact ⟨⟨load_registers current prepared _ _ h.registers,h.saved,h.cursor,h.height,h.fits,h.stack,h.heap⟩,
    birth_choose_equal _ _ (load_registers current prepared _ _ h.registers)⟩

def birth {width : Nat} (base : Nat) (current : Frame width) (prepared : Option (Frame width)) (physical : State width) : State width × Option Bool :=
  match prepared with
  | none => (physical,none)
  | some next =>
    let saved:=WordHashPhysicalStack.run base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
    let chosen:=birthInner current next saved
    (WordHashPhysicalStack.run base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1,chosen.2)

theorem birth_refines {width : Nat} (base capacity : Nat) (current : Frame width) (prepared : Option (Frame width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    Rep base capacity (WordHashInteriorLifecycle.birthRaw current prepared stack).1 (birth base current prepared physical).1 ∧
      (birth base current prepared physical).2=(WordHashInteriorLifecycle.birthRaw current prepared stack).2 := by
  cases prepared with
  | none => exact ⟨h,rfl⟩
  | some next =>
    have hp:=WordHashPhysicalStack.caller_save_refines base capacity stack physical h hw hs
    have hc:=birth_inner_refines base capacity current next _ _ hp
    have hr:=WordHashPhysicalStack.caller_restore_refines base capacity _ _ hc.1 hw
    exact ⟨hr,hc.2⟩

def metadata {width : Nat} (base : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool)
    (physical : State width) : WordHashPhysicalFrame.Outcome width :=
  let saved:=WordHashPhysicalStack.run base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
  let applied:=WordHashPhysicalFrame.raw ⟨params.bits,params.salt,word width 0,word width 0⟩ (WordHashResidentLifecycle.metadataCode lane) frame saved
  {applied with core:=WordHashPhysicalStack.run base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) applied.core}

theorem metadata_refines {width : Nat} (base capacity : Nat) (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    Rep base capacity (WordHashInteriorLifecycle.metadataRaw frame params lane stack).1 (metadata base frame params lane physical).core ∧
      (metadata base frame params lane physical).frame=(WordHashInteriorLifecycle.metadataRaw frame params lane stack).2 := by
  have hp:=WordHashPhysicalStack.caller_save_refines base capacity stack physical h hw hs
  have hc:=WordHashPhysicalFrame.raw_refines base capacity ⟨params.bits,params.salt,word width 0,word width 0⟩ (WordHashResidentLifecycle.metadataCode lane) frame _ _ hp
  have hr:=WordHashPhysicalStack.caller_restore_refines base capacity _ _ hc.1 hw
  exact ⟨hr,hc.2⟩

def install {width : Nat} (base : Nat) (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool)
    (physical : State width) : WordHashPhysicalFrame.Outcome width :=
  match creation,made with
  | some lane,some pair => metadata base frame pair.1 lane physical
  | _,_ => ⟨physical,frame⟩

theorem install_refines {width : Nat} (base capacity : Nat) (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    Rep base capacity (WordHashInteriorLifecycle.installRaw frame made creation stack).1 (install base frame made creation physical).core ∧
      (install base frame made creation physical).frame=(WordHashInteriorLifecycle.installRaw frame made creation stack).2 := by
  cases creation with
  | none => cases made <;> exact ⟨h,rfl⟩
  | some lane => cases made with
    | none => exact ⟨h,rfl⟩
    | some pair => exact metadata_refines base capacity frame pair.1 lane stack physical h hw hs

theorem install_returns_sp {width : Nat} (base capacity : Nat) (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    (install base frame made creation physical).core.sp=physical.sp := by
  have hr:=(install_refines base capacity frame made creation stack physical h hw hs).1
  apply Fin.ext
  rw [hr.height,WordHashInteriorLifecycle.install_words,h.height]

structure Ready (width : Nat) where
  core : State width
  next : Option (Frame width)

structure LogicalReady (width : Nat) where
  core : StackState width
  next : Option (Frame width)

-- Execute the continuation up to its Core call, using current word fields.
def ready {width : Nat} (base : Nat) (limit : Word width) (made : Option (WordHashResidentProducer.Made width))
    (physical : State width) : Ready width :=
  let prepared:=WordHashPhysicalPreparation.prepare base limit (WordHashFlatABI.view physical.store).frame (made.map Prod.snd) physical
  let normalized:=WordHashPhysicalCaller.raw WordHashCallerIR.normalizeCode prepared.1
  let born:=birth base (WordHashFlatABI.view normalized.store).frame prepared.2 normalized
  match prepared.2 with
  | none => ⟨born.1,none⟩
  | some next =>
    let installed:=install base next made born.2 born.1
    ⟨installed.core,some installed.frame⟩

-- Proof adapters. Physical ready does not call the logical continuation.
def readyRaw {width : Nat} (limit : Word width) (heap : Word width → Word width) (made : Option (WordHashResidentProducer.Made width))
    (stack : StackState width) : LogicalReady width :=
  let prepared:=WordHashInteriorPreparation.raw limit heap (WordHashFlatABI.view stack.store).frame (made.map Prod.snd) stack
  let normalized:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.normalizeCode prepared.1
  let born:=WordHashInteriorLifecycle.birthRaw (WordHashFlatABI.view normalized.store).frame prepared.2 normalized
  match prepared.2 with
  | none => ⟨born.1,none⟩
  | some next =>
    let installed:=WordHashInteriorLifecycle.installRaw next made born.2 born.1
    ⟨installed.1,some installed.2⟩

theorem ready_refines {width : Nat} (base capacity : Nat) (limit : Word width) (heap : Word width → Word width)
    (made : Option (WordHashResidentProducer.Made width)) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    Rep base capacity (readyRaw limit heap made stack).core (ready base limit made physical).core ∧
      (ready base limit made physical).next=(readyRaw limit heap made stack).next := by
  have hf:=WordHashPhysicalErase.frame_equal base capacity stack physical h
  have hp:=WordHashPhysicalPreparation.prepare_refines base capacity limit heap (WordHashFlatABI.view stack.store).frame (made.map Prod.snd) stack physical h hw hs
  have hpw:=WordHashInteriorPreparation.words limit heap (WordHashFlatABI.view stack.store).frame (made.map Prod.snd) stack
  generalize ep : WordHashInteriorPreparation.raw limit heap (WordHashFlatABI.view stack.store).frame (made.map Prod.snd) stack=prepared at hp hpw
  generalize ap : WordHashPhysicalPreparation.prepare base limit (WordHashFlatABI.view stack.store).frame (made.map Prod.snd) physical=actualPrepared at hp
  have hn:=WordHashPhysicalCaller.raw_refines base capacity WordHashCallerIR.normalizeCode _ _ hp.1
  have hnw:=WordHashInteriorStepCost.caller_words WordHashCallerIR.normalizeCode prepared.1
  generalize en : WordHashInteriorKernelCost.callerRaw WordHashCallerIR.normalizeCode prepared.1=normalized at hn hnw
  generalize an : WordHashPhysicalCaller.raw WordHashCallerIR.normalizeCode actualPrepared.1=actualNormalized at hn
  have hfn:=WordHashPhysicalErase.frame_equal base capacity _ _ hn
  have hb:=birth_refines base capacity (WordHashFlatABI.view normalized.store).frame prepared.2 normalized actualNormalized hn hw
    (by rw [hnw,hpw];exact hs)
  have hbw:=WordHashInteriorLifecycle.birth_words (WordHashFlatABI.view normalized.store).frame prepared.2 normalized
  generalize eb : WordHashInteriorLifecycle.birthRaw (WordHashFlatABI.view normalized.store).frame prepared.2 normalized=born at hb hbw
  generalize ab : birth base (WordHashFlatABI.view normalized.store).frame prepared.2 actualNormalized=actualBorn at hb
  unfold ready readyRaw
  dsimp only
  rw [hf]
  try rw [ep]
  try rw [ap]
  try rw [en]
  try rw [an]
  rw [hp.2,hfn]
  try rw [eb]
  try rw [ab]
  rw [hb.2]
  cases result : prepared.2 with
  | none => exact ⟨hb.1,rfl⟩
  | some next =>
    have hi:=install_refines base capacity next made born.2 born.1 actualBorn.1 hb.1 hw
      (by rw [hbw,hnw,hpw];exact hs)
    exact ⟨hi.1,congrArg some hi.2⟩

def dispatchRaw {width : Nat} (limit : Word width) (heap : Word width → Word width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) (prepared : LogicalReady width) :=
  match prepared.next with
  | none =>
    let restored:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.restoreCode prepared.core
    (restored,WordHashInteriorStepCost.outcome restored false)
  | some next =>
    let called:=WordHashInteriorStepCost.protectedCoreRaw limit next heap scratch edit prepared.core
    let committed:=WordHashInteriorStepCost.finishRaw limit scratch raw called.2 called.1
    (committed,WordHashInteriorStepCost.outcome committed called.2.accepted)

theorem continuation_factor {width : Nat} (limit : Word width) (heap : Word width → Word width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) (made : Option (WordHashResidentProducer.Made width)) (stack : StackState width) :
    WordHashPhysicalProducer.continueRaw limit heap scratch edit raw stack made=
      dispatchRaw limit heap scratch edit raw (readyRaw limit heap made stack) := by
  unfold WordHashPhysicalProducer.continueRaw dispatchRaw readyRaw
  dsimp only
  generalize ep : WordHashInteriorPreparation.raw limit heap (WordHashFlatABI.view stack.store).frame (made.map Prod.snd) stack=prepared
  generalize en : WordHashInteriorKernelCost.callerRaw WordHashCallerIR.normalizeCode prepared.1=normalized
  generalize eb : WordHashInteriorLifecycle.birthRaw (WordHashFlatABI.view normalized.store).frame prepared.2 normalized=born
  cases prepared.2 with
  | none => rfl
  | some next =>
    generalize ei : WordHashInteriorLifecycle.installRaw next made born.2 born.1=installed
    rfl

theorem ready_words {width : Nat} (limit : Word width) (heap : Word width → Word width)
    (made : Option (WordHashResidentProducer.Made width)) (stack : StackState width) :
    (readyRaw limit heap made stack).core.words=stack.words := by
  unfold readyRaw
  dsimp only
  split
  · rw [WordHashInteriorLifecycle.birth_words,WordHashInteriorStepCost.caller_words,WordHashInteriorPreparation.words]
  · rw [WordHashInteriorLifecycle.install_words,WordHashInteriorLifecycle.birth_words,WordHashInteriorStepCost.caller_words,WordHashInteriorPreparation.words]

def front {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : State width) : Ready width :=
  let made:=WordHashPhysicalProducer.start base limit frame scratch raw physical
  ready base limit made.2 made.1

def frontRaw {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (stack : StackState width) : LogicalReady width :=
  let made:=WordHashPhysicalProducer.startRaw limit frame heap scratch raw stack
  readyRaw limit heap made.2 made.1

theorem front_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    Rep base capacity (frontRaw limit frame heap scratch raw stack).core (front base limit frame scratch raw physical).core ∧
      (front base limit frame scratch raw physical).next=(frontRaw limit frame heap scratch raw stack).next := by
  have hp:=WordHashPhysicalProducer.start_refines base capacity limit frame heap scratch raw stack physical h hm hw hs
  unfold front frontRaw
  dsimp only
  rw [hp.2]
  exact ready_refines base capacity limit heap _ _ _ hp.1 hw (by rw [WordHashPhysicalProducer.start_words];exact hs)

theorem step_front_factor {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (stack : StackState width) :
    WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack=
      dispatchRaw limit heap scratch edit raw (frontRaw limit frame heap scratch raw stack) := by
  rw [WordHashPhysicalProducer.step_prefix_factor,continuation_factor]
  rfl

theorem front_returns_sp {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    (front base limit frame scratch raw physical).core.sp=physical.sp := by
  have hr:=(front_refines base capacity limit frame heap scratch raw stack physical h hm hw hs).1
  apply Fin.ext
  rw [hr.height,frontRaw,ready_words,WordHashPhysicalProducer.start_words,h.height]

end DynamicLexBFS.WordHashPhysicalLifecycle
