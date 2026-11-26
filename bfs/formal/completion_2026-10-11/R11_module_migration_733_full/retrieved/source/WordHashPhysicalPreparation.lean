module
public import WordHashPhysicalProducer

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalPreparation
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashFlatCaller (Store)
open WordHashInteriorPreparation (Instruction Test)
open WordHashWordProgram (Context)

def wordExecute {width : Nat} (destination requested limit : Word width) : Instruction → Store width → Store width
  | .twice,state => WordHashFlatCaller.write state (.argument .start) (word width ((word width 2).val*(state.registers (.frame .current .oldCapacity)).val))
  | .minimum,state => WordHashFlatCaller.write state (.argument .start) (word width 4)
  | .half,state => WordHashFlatCaller.write state (.argument .start) (word width ((state.registers (.frame .current .oldCapacity)).val/2))
  | .destination,state => WordHashFlatCaller.write state (.argument .start) destination
  | .requested,state => WordHashFlatCaller.write state (.argument .capacity) requested
  | .limit,state => WordHashFlatCaller.write state (.parameter .bits) limit
  | .firstRequested,state => WordHashFlatCaller.write state (.argument .initialized) (state.registers (.argument .capacity))
  | .firstExisting,state => WordHashFlatCaller.write state (.argument .initialized) (state.registers (.frame .current .firstReserved))
  | .secondRequested,state => WordHashFlatCaller.write state (.argument .live) (state.registers (.argument .capacity))
  | .secondExisting,state => WordHashFlatCaller.write state (.argument .live) (state.registers (.frame .current .secondReserved))
  | .firstLane,state => WordHashFlatCaller.write state (.parameter .salt) (flag width false)
  | .secondLane,state => WordHashFlatCaller.write state (.parameter .salt) (flag width true)

def execute {width : Nat} (destination requested limit : Word width) (instruction : Instruction) (state : State width) : State width :=
  {state with store:=wordExecute destination requested limit instruction state.store}

theorem instruction_registers {width : Nat} (destination requested limit : Word width) (instruction : Instruction)
    (stack : StackState width) (physical : Store width) (h : physical.registers=stack.store.registers) :
    (wordExecute destination requested limit instruction physical).registers=
      (WordHashInteriorPreparation.execute destination requested limit instruction stack).store.registers := by
  cases instruction <;> simp only [wordExecute,WordHashInteriorPreparation.execute,WordHashFlatCaller.write,h]

theorem execute_refines {width : Nat} (base capacity : Nat) (destination requested limit : Word width) (instruction : Instruction)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical) :
    Rep base capacity (WordHashInteriorPreparation.execute destination requested limit instruction stack) (execute destination requested limit instruction physical) := by
  cases instruction <;> exact ⟨instruction_registers _ _ _ _ _ _ h.registers,h.saved,h.cursor,h.height,h.fits,h.stack,h.heap⟩

def primitive {width : Nat} (instruction : Instruction) (physical : State width) : State width :=
  execute (word width 0) (word width 0) (word width 0) instruction physical

def test {width : Nat} (state : Store width) : Test → Bool
  | .full => decide ((state.registers (.frame .current .count)).val=(state.registers (.frame .current .oldCapacity)).val)
  | .smallDouble => decide ((state.registers (.argument .start)).val<(word width 4).val)
  | .low => decide ((state.registers (.frame .current .oldCapacity)).val<(word width 8).val)
  | .dense => decide ((state.registers (.frame .current .oldCapacity)).val<(word width ((word width 4).val*(state.registers (.frame .current .count)).val)).val)
  | .same => decide ((state.registers (.argument .capacity)).val=(state.registers (.argument .start)).val)
  | .positive => decide ((word width 0).val<(state.registers (.argument .capacity)).val)
  | .exceeds => decide ((state.registers (.parameter .bits)).val<(state.registers (.argument .capacity)).val)
  | .firstFree => decide ((state.registers (.frame .current .firstReserved)).val=(word width 0).val)
  | .secondFree => decide ((state.registers (.frame .current .secondReserved)).val=(word width 0).val)

theorem test_equal {width : Nat} (base capacity : Nat) (condition : Test) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) : test physical.store condition=WordHashInteriorPreparation.test stack condition := by
  cases condition <;> simp only [test,WordHashInteriorPreparation.test,h.registers]

def target {width : Nat} (physical : State width) : State width × Option (Word width) :=
  if test physical.store .full then
    let twice:=primitive .twice physical
    let changed:=if test twice.store .smallDouble then primitive .minimum twice else twice
    (changed,some (changed.store.registers (.argument .start)))
  else if test physical.store .low then (physical,none) else
    if test physical.store .dense then (physical,none) else
      let changed:=primitive .half physical
      (changed,some (changed.store.registers (.argument .start)))

theorem target_refines {width : Nat} (base capacity : Nat) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) :
    Rep base capacity (WordHashInteriorPreparation.targetRaw stack).1 (target physical).1 ∧
      (target physical).2=(WordHashInteriorPreparation.targetRaw stack).2 := by
  have ht:=execute_refines base capacity (word width 0) (word width 0) (word width 0) .twice stack physical h
  have hm:=execute_refines base capacity (word width 0) (word width 0) (word width 0) .minimum _ _ ht
  have hh:=execute_refines base capacity (word width 0) (word width 0) (word width 0) .half stack physical h
  have hsmall : test (primitive .twice physical).store .smallDouble=
      WordHashInteriorPreparation.test (WordHashInteriorPreparation.primitive .twice stack) .smallDouble := test_equal base capacity .smallDouble _ _ ht
  unfold target WordHashInteriorPreparation.targetRaw
  dsimp only
  rw [test_equal base capacity .full _ _ h,test_equal base capacity .low _ _ h,test_equal base capacity .dense _ _ h,
    hsmall]
  split
  · split
    · exact ⟨hm,congrArg (fun regs=>some (regs (.argument .start))) hm.registers⟩
    · exact ⟨ht,congrArg (fun regs=>some (regs (.argument .start))) ht.registers⟩
  · split
    · exact ⟨h,rfl⟩
    · split
      · exact ⟨h,rfl⟩
      · exact ⟨hh,congrArg (fun regs=>some (regs (.argument .start))) hh.registers⟩

def loadInputs {width : Nat} (destination requested limit : Word width) (physical : State width) : State width :=
  execute destination requested limit .limit (execute destination requested limit .requested (execute destination requested limit .destination physical))

theorem load_refines {width : Nat} (base capacity : Nat) (destination requested limit : Word width)
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical) :
    Rep base capacity (WordHashInteriorPreparation.loadInputs destination requested limit stack) (loadInputs destination requested limit physical) :=
  execute_refines base capacity destination requested limit .limit _ _
    (execute_refines base capacity destination requested limit .requested _ _ (execute_refines base capacity destination requested limit .destination stack physical h))

def reservationView {width : Nat} (physical : State width) : Context width :=
  ⟨physical.store.registers (.argument .capacity),physical.store.registers (.parameter .salt),
    physical.store.registers (.argument .initialized),physical.store.registers (.argument .live)⟩

theorem reservation_view_equal {width : Nat} (base capacity : Nat) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) : reservationView physical=WordHashInteriorPreparation.reservationView stack := by
  simp only [reservationView,WordHashInteriorPreparation.reservationView,h.registers]

def reserve {width : Nat} (physical : State width) : State width × Option (Context width) :=
  if test physical.store .positive then
    if test physical.store .exceeds then (physical,none) else
      if test physical.store .firstFree then
        let changed:=primitive .firstLane (primitive .secondExisting (primitive .firstRequested physical))
        (changed,some (reservationView changed))
      else if test physical.store .secondFree then
        let changed:=primitive .secondLane (primitive .secondRequested (primitive .firstExisting physical))
        (changed,some (reservationView changed))
      else (physical,none)
  else (physical,none)

theorem reserve_refines {width : Nat} (base capacity : Nat) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) :
    Rep base capacity (WordHashInteriorPreparation.reserveRaw stack).1 (reserve physical).1 ∧
      (reserve physical).2=(WordHashInteriorPreparation.reserveRaw stack).2 := by
  have first:=execute_refines base capacity (word width 0) (word width 0) (word width 0) .firstLane _ _
    (execute_refines base capacity (word width 0) (word width 0) (word width 0) .secondExisting _ _
      (execute_refines base capacity (word width 0) (word width 0) (word width 0) .firstRequested stack physical h))
  have second:=execute_refines base capacity (word width 0) (word width 0) (word width 0) .secondLane _ _
    (execute_refines base capacity (word width 0) (word width 0) (word width 0) .secondRequested _ _
      (execute_refines base capacity (word width 0) (word width 0) (word width 0) .firstExisting stack physical h))
  unfold reserve WordHashInteriorPreparation.reserveRaw
  dsimp only
  rw [test_equal base capacity .positive _ _ h,test_equal base capacity .exceeds _ _ h,
    test_equal base capacity .firstFree _ _ h,test_equal base capacity .secondFree _ _ h]
  split
  · split
    · exact ⟨h,rfl⟩
    · split
      · exact ⟨first,congrArg some (reservation_view_equal base capacity _ _ first)⟩
      · split
        · exact ⟨second,congrArg some (reservation_view_equal base capacity _ _ second)⟩
        · exact ⟨h,rfl⟩
  · exact ⟨h,rfl⟩

def finish {width : Nat} (limit : Word width) (supply selected : Option (Word width)) (physical : State width) : State width × Option (Frame width) :=
  match selected with
  | none => (physical,some (WordHashFlatABI.view physical.store).frame)
  | some destination => match supply with
    | none => (physical,none)
    | some requested =>
      let loaded:=loadInputs destination requested limit physical
      if test loaded.store .same then
        let reserved:=reserve loaded
        match reserved.2 with
        | none => (reserved.1,none)
        | some context =>
          let entered:=WordHashPhysicalFrame.raw context WordHashInteriorPreparation.enteredCode (WordHashFlatABI.view reserved.1.store).frame reserved.1
          (entered.core,some entered.frame)
      else (loaded,none)

theorem finish_refines {width : Nat} (base capacity : Nat) (limit : Word width) (supply selected : Option (Word width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical) :
    Rep base capacity (WordHashInteriorPreparation.finishRaw limit supply selected stack).1 (finish limit supply selected physical).1 ∧
      (finish limit supply selected physical).2=(WordHashInteriorPreparation.finishRaw limit supply selected stack).2 := by
  cases selected with
  | none => exact ⟨h,congrArg some (WordHashPhysicalErase.frame_equal base capacity stack physical h)⟩
  | some destination => cases supply with
    | none => exact ⟨h,rfl⟩
    | some requested =>
      have hl:=load_refines base capacity destination requested limit stack physical h
      have hr:=reserve_refines base capacity _ _ hl
      unfold finish WordHashInteriorPreparation.finishRaw
      dsimp only
      rw [test_equal base capacity .same _ _ hl,hr.2]
      split
      · cases result : (WordHashInteriorPreparation.reserveRaw (WordHashInteriorPreparation.loadInputs destination requested limit stack)).2 with
        | none => exact ⟨hr.1,rfl⟩
        | some context =>
          have hf:=WordHashPhysicalErase.frame_equal base capacity _ _ hr.1
          rw [hf]
          have he:=WordHashPhysicalFrame.raw_refines base capacity context WordHashInteriorPreparation.enteredCode
            (WordHashFlatABI.view (WordHashInteriorPreparation.reserveRaw (WordHashInteriorPreparation.loadInputs destination requested limit stack)).1.store).frame _ _ hr.1
          exact ⟨he.1,congrArg some he.2⟩
      · exact ⟨hl,rfl⟩

def inner {width : Nat} (limit : Word width) (frame : Frame width) (supply : Option (Word width)) (physical : State width) : State width × Option (Frame width) :=
  let normalized:=WordHashPhysicalFrame.normalize frame physical
  if WordHashInteriorSelector.test normalized.core.store .migrating then (normalized.core,some normalized.frame) else
    let selected:=target normalized.core
    finish limit supply selected.2 selected.1

theorem inner_refines {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (supply : Option (Word width))
    (stack : StackState width) (physical : State width) (h : Rep base capacity stack physical) :
    Rep base capacity (WordHashInteriorPreparation.innerRaw limit frame supply stack).1 (inner limit frame supply physical).1 ∧
      (inner limit frame supply physical).2=(WordHashInteriorPreparation.innerRaw limit frame supply stack).2 := by
  have hn:=WordHashPhysicalFrame.normalize_refines base capacity frame stack physical h
  have ht:=target_refines base capacity _ _ hn.1
  unfold inner WordHashInteriorPreparation.innerRaw
  dsimp only
  rw [WordHashPhysicalProducer.selector_test_equal .migrating _ _ hn.1.registers,ht.2]
  split
  · exact ⟨hn.1,congrArg some hn.2⟩
  · exact finish_refines base capacity limit supply _ _ _ ht.1

def prepare {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (supply : Option (Word width))
    (physical : State width) : State width × Option (Frame width) :=
  let saved:=WordHashPhysicalStack.run base (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) physical
  let chosen:=inner limit frame supply saved
  (WordHashPhysicalStack.run base (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1,chosen.2)

theorem prepare_refines {width : Nat} (base capacity : Nat) (limit : Word width) (heap : Word width → Word width)
    (frame : Frame width) (supply : Option (Word width)) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    Rep base capacity (WordHashInteriorPreparation.raw limit heap frame supply stack).1 (prepare base limit frame supply physical).1 ∧
      (prepare base limit frame supply physical).2=(WordHashInteriorPreparation.raw limit heap frame supply stack).2 := by
  have hp:=WordHashPhysicalStack.caller_save_refines base capacity stack physical h hw hs
  have hc:=inner_refines base capacity limit frame supply _ _ hp
  have hr:=WordHashPhysicalStack.caller_restore_refines base capacity _ _ hc.1 hw
  exact ⟨hr,hc.2⟩

theorem prepare_returns_sp {width : Nat} (base capacity : Nat) (limit : Word width) (heap : Word width → Word width)
    (frame : Frame width) (supply : Option (Word width)) (stack : StackState width) (physical : State width)
    (h : Rep base capacity stack physical) (hw : base+capacity<2^width) (hs : stack.words.length+79≤capacity) :
    (prepare base limit frame supply physical).1.sp=physical.sp := by
  have hr:=(prepare_refines base capacity limit heap frame supply stack physical h hw hs).1
  apply Fin.ext
  rw [hr.height,WordHashInteriorPreparation.words,h.height]

end DynamicLexBFS.WordHashPhysicalPreparation
