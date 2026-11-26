module
public import WordHashPhysicalStepEntry

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalProducer
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashFlatCaller (Store)

theorem selector_registers {width : Nat} (instruction : WordHashInteriorSelector.Instruction) (left right : Store width)
    (h : left.registers=right.registers) :
    (WordHashInteriorSelector.execute instruction left).registers=(WordHashInteriorSelector.execute instruction right).registers := by
  cases instruction <;> simp only [WordHashInteriorSelector.execute,WordHashFlatCaller.write,h]

def selectorExecute {width : Nat} (instruction : WordHashInteriorSelector.Instruction) (state : State width) : State width :=
  {state with store:=WordHashInteriorSelector.execute instruction state.store}

theorem selector_execute_refines {width : Nat} (base capacity : Nat) (instruction : WordHashInteriorSelector.Instruction)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical) :
    Rep base capacity {stack with store:=WordHashInteriorSelector.execute instruction stack.store} (selectorExecute instruction physical) := by
  cases instruction <;> exact ⟨selector_registers _ _ _ h.registers,h.saved,h.cursor,h.height,h.fits,h.stack,h.heap⟩

theorem selector_test_equal {width : Nat} (condition : WordHashInteriorSelector.Test) (left right : Store width)
    (h : left.registers=right.registers) : WordHashInteriorSelector.test left condition=WordHashInteriorSelector.test right condition := by
  cases condition <;> simp only [WordHashInteriorSelector.test,h]

def choose {width : Nat} (state : State width) : State width × Option (Word width) :=
  let loaded:=selectorExecute .bits state
  if WordHashInteriorSelector.test loaded.store .migrating then (loaded,none) else
    if WordHashInteriorSelector.test loaded.store .full then
      let changed:=selectorExecute .grow loaded
      (changed,some (changed.store.registers (.argument .start)))
    else if WordHashInteriorSelector.test loaded.store .low then (loaded,none) else
      let quarter:=selectorExecute .quarter loaded
      if WordHashInteriorSelector.test quarter.store .dense then (quarter,none) else
        let changed:=selectorExecute .shrink quarter
        (changed,some (changed.store.registers (.argument .start)))

theorem choose_refines {width : Nat} (base capacity : Nat) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) :
    Rep base capacity (WordHashInteriorSelector.chooseRaw stack).1 (choose physical).1 ∧
      (choose physical).2=(WordHashInteriorSelector.chooseRaw stack).2 := by
  have hl:=selector_execute_refines base capacity .bits stack physical h
  have hg:=selector_execute_refines base capacity .grow _ _ hl
  have hq:=selector_execute_refines base capacity .quarter _ _ hl
  have hs:=selector_execute_refines base capacity .shrink _ _ hq
  unfold choose WordHashInteriorSelector.chooseRaw
  dsimp only
  rw [selector_test_equal .migrating _ _ hl.registers,selector_test_equal .full _ _ hl.registers,
    selector_test_equal .low _ _ hl.registers,selector_test_equal .dense _ _ hq.registers]
  split
  · exact ⟨hl,rfl⟩
  · split
    · exact ⟨hg,congrArg (fun regs=>some (regs (.argument .start))) hg.registers⟩
    · split
      · exact ⟨hl,rfl⟩
      · split
        · exact ⟨hq,rfl⟩
        · exact ⟨hs,congrArg (fun regs=>some (regs (.argument .start))) hs.registers⟩

def selector {width : Nat} (base : Nat) (frame : Frame width) (physical : State width) : State width × Option (Word width) :=
  let saved:=WordHashPhysicalStack.run base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
  let normalized:=WordHashPhysicalFrame.normalize frame saved
  let chosen:=choose normalized.core
  (WordHashPhysicalStack.run base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1,chosen.2)

theorem selector_refines {width : Nat} (base capacity : Nat) (frame : Frame width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    Rep base capacity (WordHashInteriorSelector.raw frame stack).1 (selector base frame physical).1 ∧
      (selector base frame physical).2=(WordHashInteriorSelector.raw frame stack).2 := by
  have hp:=WordHashPhysicalStack.caller_save_refines base capacity stack physical h hw hs
  have hn:=WordHashPhysicalFrame.normalize_refines base capacity frame _ _ hp
  have hc:=choose_refines base capacity _ _ hn.1
  have hr:=WordHashPhysicalStack.caller_restore_refines base capacity _ _ hc.1 hw
  exact ⟨hr,hc.2⟩

theorem candidate_instruction_registers {width : Nat} (bits raw : Word width) (instruction : WordHashInteriorCandidate.Instruction)
    (left right : Store width) (h : left.registers=right.registers) :
    (WordHashInteriorCandidate.execute bits raw instruction left).registers=(WordHashInteriorCandidate.execute bits raw instruction right).registers := by
  cases instruction <;> simp only [WordHashInteriorCandidate.execute,WordHashFlatCaller.write,h]

theorem candidate_run_registers {width : Nat} (bits raw : Word width) (code : List WordHashInteriorCandidate.Instruction)
    (left right : Store width) (h : left.registers=right.registers) :
    (WordHashInteriorCandidate.run bits raw code left).registers=(WordHashInteriorCandidate.run bits raw code right).registers := by
  induction code generalizing left right with
  | nil => exact h
  | cons instruction rest ih => exact ih _ _ (candidate_instruction_registers bits raw instruction left right h)

theorem candidate_valid_equal {width : Nat} (left right : Store width) (h : left.registers=right.registers) :
    WordHashInteriorCandidate.valid left=WordHashInteriorCandidate.valid right := by simp only [WordHashInteriorCandidate.valid,h]

theorem candidate_compute_registers {width : Nat} (bits raw : Word width) (left right : Store width) (h : left.registers=right.registers) :
    (WordHashInteriorCandidate.compute bits raw left).registers=(WordHashInteriorCandidate.compute bits raw right).registers := by
  have hi:=candidate_run_registers bits raw WordHashInteriorCandidate.inputCode left right h
  unfold WordHashInteriorCandidate.compute
  dsimp only
  rw [candidate_valid_equal _ _ hi]
  split
  · exact candidate_run_registers bits raw WordHashInteriorCandidate.bodyCode _ _ hi
  · exact hi

def compute {width : Nat} (bits raw : Word width) (physical : State width) : State width :=
  {physical with store:=WordHashInteriorCandidate.compute bits raw physical.store}

theorem compute_refines {width : Nat} (base capacity : Nat) (bits raw : Word width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) :
    Rep base capacity {stack with store:=WordHashInteriorCandidate.compute bits raw stack.store} (compute bits raw physical) := by
  refine ⟨candidate_compute_registers bits raw _ _ h.registers,h.saved,h.cursor,h.height,h.fits,?_,?_⟩
  · change WordHashPhysicalStack.StackRep base stack.words (WordHashInteriorCandidate.compute bits raw physical.store).heap
    rw [WordHashInteriorCandidate.compute_heap];exact h.stack
  · intro a ha
    change (WordHashInteriorCandidate.compute bits raw physical.store).heap a=(WordHashInteriorCandidate.compute bits raw stack.store).heap a
    rw [WordHashInteriorCandidate.compute_heap,WordHashInteriorCandidate.compute_heap]
    exact h.heap a ha

theorem candidate_view_equal {width : Nat} (left right : Store width) (h : left.registers=right.registers) :
    WordHashInteriorCandidate.view left=WordHashInteriorCandidate.view right := by simp only [WordHashInteriorCandidate.view,h]

def candidate {width : Nat} (base : Nat) (bits raw : Word width) (physical : State width) : State width × Option (WordHashResidentProducer.Made width) :=
  let saved:=WordHashPhysicalStack.run base WordHashInteriorCandidate.saveCode physical
  let computed:=compute bits raw saved
  let result:=WordHashInteriorCandidate.view computed.store
  (WordHashPhysicalStack.run base WordHashInteriorCandidate.restoreCode computed,result)

theorem candidate_refines {width : Nat} (base capacity : Nat) (bits raw : Word width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hw : base+capacity<2^width) (hs : stack.words.length+6≤capacity) :
    Rep base capacity (WordHashInteriorCandidate.raw bits raw stack).1 (candidate base bits raw physical).1 ∧
      (candidate base bits raw physical).2=(WordHashInteriorCandidate.raw bits raw stack).2 := by
  have hp:=WordHashPhysicalStack.run_refines base capacity WordHashInteriorCandidate.saveCode stack physical h (by repeat' constructor) hw
    (by simpa only [WordHashInteriorCandidate.saveCode,WordHashInteriorStackPeak.pushCount,WordHashInteriorStackPeak.pushes] using hs)
  have hc:=compute_refines base capacity bits raw _ _ hp
  have hr:=WordHashPhysicalStack.run_refines base capacity WordHashInteriorCandidate.restoreCode _ _ hc (by repeat' constructor) hw
    (by simpa only [WordHashInteriorCandidate.restoreCode,WordHashInteriorStackPeak.pushCount,WordHashInteriorStackPeak.pushes,Nat.add_zero] using hc.fits)
  exact ⟨hr,candidate_view_equal _ _ hc.registers⟩

def produce {width : Nat} (base : Nat) (frame : Frame width) (raw : Word width) (physical : State width) : State width × Option (WordHashResidentProducer.Made width) :=
  let selected:=selector base frame physical
  match selected.2 with
  | none => (selected.1,none)
  | some bits => candidate base bits raw selected.1

theorem produce_refines {width : Nat} (base capacity : Nat) (heap : Word width → Word width) (frame : Frame width) (raw : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    Rep base capacity (WordHashInteriorProducer.produceRaw heap frame raw stack).1 (produce base frame raw physical).1 ∧
      (produce base frame raw physical).2=(WordHashInteriorProducer.produceRaw heap frame raw stack).2 := by
  have hl:=selector_refines base capacity frame stack physical h hw hs
  unfold produce WordHashInteriorProducer.produceRaw
  dsimp only
  rw [hl.2]
  cases choice : (WordHashInteriorSelector.raw frame stack).2 with
  | none => exact ⟨hl.1,rfl⟩
  | some bits =>
    exact candidate_refines base capacity bits raw _ _ hl.1 hw (by rw [WordHashInteriorSelector.words];omega)

theorem produce_registers_restored {width : Nat} (base capacity : Nat) (heap : Word width → Word width) (frame : Frame width) (raw : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    (produce base frame raw physical).1.store.registers=physical.store.registers := by
  have hr:=(produce_refines base capacity heap frame raw stack physical h hw hs).1
  exact hr.registers.trans ((congrArg (fun state=>state.registers) (WordHashInteriorProducer.produce_store heap frame raw stack)).trans h.registers.symm)

theorem produce_returns_sp {width : Nat} (base capacity : Nat) (heap : Word width → Word width) (frame : Frame width) (raw : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    (produce base frame raw physical).1.sp=physical.sp := by
  have hr:=(produce_refines base capacity heap frame raw stack physical h hw hs).1
  apply Fin.ext
  rw [hr.height,WordHashInteriorProducer.produce_words,h.height]

def start {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (scratch : Packet width) (raw : Word width)
    (physical : State width) : State width × Option (WordHashResidentProducer.Made width) :=
  let entered:=WordHashPhysicalStepEntry.enter limit frame scratch raw physical
  let saved:=WordHashPhysicalCaller.raw WordHashCallerIR.saveCode entered
  produce base (WordHashFlatABI.view saved.store).frame raw saved

-- Proof adapters only. Runtime start/produce do not call these definitions.
def startRaw {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (stack : StackState width) :=
  let entered:=WordHashInteriorStepCost.enterRaw limit frame heap scratch raw stack
  let saved:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.saveCode entered
  WordHashInteriorProducer.produceRaw heap (WordHashFlatABI.view saved.store).frame raw saved

theorem start_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    Rep base capacity (startRaw limit frame heap scratch raw stack).1 (start base limit frame scratch raw physical).1 ∧
      (start base limit frame scratch raw physical).2=(startRaw limit frame heap scratch raw stack).2 := by
  have he:=WordHashPhysicalStepEntry.enter_refines base capacity limit frame heap scratch raw stack physical h hm
  have hc:=WordHashPhysicalCaller.raw_refines base capacity WordHashCallerIR.saveCode _ _ he
  have hf:=WordHashPhysicalErase.frame_equal base capacity _ _ hc
  unfold start startRaw
  dsimp only
  rw [hf]
  exact produce_refines base capacity heap _ raw _ _ hc hw hs

theorem start_words {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (stack : StackState width) :
    (startRaw limit frame heap scratch raw stack).1.words=stack.words := by
  unfold startRaw
  rw [WordHashInteriorProducer.produce_words]
  rfl

def continueRaw {width : Nat} (limit : Word width) (heap : Word width → Word width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) (stack : StackState width) (made : Option (WordHashResidentProducer.Made width)) :=
  let prepared:=WordHashInteriorPreparation.raw limit heap (WordHashFlatABI.view stack.store).frame (made.map Prod.snd) stack
  let normalized:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.normalizeCode prepared.1
  let born:=WordHashInteriorLifecycle.birthRaw (WordHashFlatABI.view normalized.store).frame prepared.2 normalized
  match prepared.2 with
  | none =>
    let restored:=WordHashInteriorKernelCost.callerRaw WordHashCallerIR.restoreCode born.1
    (restored,WordHashInteriorStepCost.outcome restored false)
  | some next =>
    let installed:=WordHashInteriorLifecycle.installRaw next made born.2 born.1
    let called:=WordHashInteriorStepCost.protectedCoreRaw limit installed.2 heap scratch edit installed.1
    let committed:=WordHashInteriorStepCost.finishRaw limit scratch raw called.2 called.1
    (committed,WordHashInteriorStepCost.outcome committed called.2.accepted)

theorem step_prefix_factor {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (edit : WordHashResizeMode.Edit width) (raw : Word width) (stack : StackState width) :
    WordHashInteriorStepCost.executeRaw limit frame heap scratch edit raw stack=
      continueRaw limit heap scratch edit raw (startRaw limit frame heap scratch raw stack).1 (startRaw limit frame heap scratch raw stack).2 := by
  unfold WordHashInteriorStepCost.executeRaw continueRaw startRaw
  dsimp only
  simp only [WordHashFlatABI.view,WordHashInteriorProducer.produce_store,WordHashInteriorStepCost.saved_frame]
  rfl

theorem start_returns_sp {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (raw : Word width) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → stack.store.heap a=heap a)
    (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    (start base limit frame scratch raw physical).1.sp=physical.sp := by
  have hr:=(start_refines base capacity limit frame heap scratch raw stack physical h hm hw hs).1
  apply Fin.ext
  rw [hr.height,start_words,h.height]

end DynamicLexBFS.WordHashPhysicalProducer
