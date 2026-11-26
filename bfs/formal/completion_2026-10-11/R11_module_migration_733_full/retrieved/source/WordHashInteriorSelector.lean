module
public import WordHashInteriorCandidate
public import WordHashInteriorRegisterStack

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorSelector
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)
open WordHashFlatCaller (Store)

inductive Instruction where
  | bits | grow | quarter | shrink

def execute {width : Nat} : Instruction → Store width → Store width
  | .bits,state => WordHashFlatCaller.write state (.argument .start)
      (if (state.registers (.frame .current .source)).val=1 then state.registers (.frame .current .secondBits)
       else state.registers (.frame .current .firstBits))
  | .grow,state => WordHashFlatCaller.write state (.argument .start)
      (word width ((state.registers (.argument .start)).val+(word width 1).val))
  | .quarter,state => WordHashFlatCaller.write state (.argument .capacity)
      (word width ((state.registers (.frame .current .oldCapacity)).val/4))
  | .shrink,state => WordHashFlatCaller.write state (.argument .start)
      (word width ((state.registers (.argument .start)).val-(word width 1).val))

def instructionWork : Instruction → Nat
  | .bits => 6
  | .grow | .quarter => 4
  | .shrink => 5

inductive Test where
  | migrating | full | low | dense

def test {width : Nat} (state : Store width) : Test → Bool
  | .migrating => decide ((state.registers (.frame .current .tag)).val=1)
  | .full => decide ((state.registers (.frame .current .count)).val=(state.registers (.frame .current .oldCapacity)).val)
  | .low => decide ((state.registers (.frame .current .oldCapacity)).val<(word width 8).val)
  | .dense => decide ((state.registers (.argument .capacity)).val<(state.registers (.frame .current .count)).val)

def decision {width : Nat} (frame : Frame width) : Option (Word width) :=
  if frame.tag.val=1 then none else
    let bits:=if unflag frame.source then frame.secondBits else frame.firstBits
    if frame.count.val=frame.oldCapacity.val then some (word width (bits.val+(word width 1).val))
    else if frame.oldCapacity.val<(word width 8).val then none else
      if (word width (frame.oldCapacity.val/4)).val<frame.count.val then none
      else some (word width (bits.val-(word width 1).val))

def chooseRaw {width : Nat} (state : StackState width) : StackState width × Option (Word width) :=
  let loaded:={state with store:=execute .bits state.store}
  if test loaded.store .migrating then (loaded,none) else
    if test loaded.store .full then
      let changed:={loaded with store:=execute .grow loaded.store}
      (changed,some (changed.store.registers (.argument .start)))
    else if test loaded.store .low then (loaded,none) else
      let quarter:={loaded with store:=execute .quarter loaded.store}
      if test quarter.store .dense then (quarter,none) else
        let changed:={quarter with store:=execute .shrink quarter.store}
        (changed,some (changed.store.registers (.argument .start)))

def chooseProfile {width : Nat} (state : StackState width) : (StackState width × Option (Word width)) × Nat :=
  let loaded:={state with store:=execute .bits state.store}
  let start:=instructionWork .bits+1
  if test loaded.store .migrating then ((loaded,none),start+4+1) else
    if test loaded.store .full then
      let changed:={loaded with store:=execute .grow loaded.store}
      ((changed,some (changed.store.registers (.argument .start))),start+4+4+instructionWork .grow+1+2)
    else if test loaded.store .low then ((loaded,none),start+4+4+4+1) else
      let quarter:={loaded with store:=execute .quarter loaded.store}
      let common:=start+4+4+4+instructionWork .quarter+1+4
      if test quarter.store .dense then ((quarter,none),common+1) else
        let changed:={quarter with store:=execute .shrink quarter.store}
        ((changed,some (changed.store.registers (.argument .start))),common+instructionWork .shrink+1+2)

theorem choose_erasure {width : Nat} (state : StackState width) : chooseRaw state=(chooseProfile state).1 := by
  simp only [chooseRaw,chooseProfile]
  repeat' first | rfl | split

theorem choose_result {width : Nat} (state : StackState width) :
    (chooseRaw state).2=decision (WordHashFlatCaller.decode state.store).active.frame := by
  simp [chooseRaw,decision,test,execute,WordHashFlatCaller.decode,WordHashCallerLayout.decode,
    WordHashCallerLayout.frameView,WordHashFlatControl.unflag,WordHashFlatCaller.write,WordHashCallerLayout.write,decide_eq_true_eq]
  repeat' first | rfl | (split <;> try simp_all only [])

theorem choose_words {width : Nat} (state : StackState width) : (chooseRaw state).1.words=state.words := by
  unfold chooseRaw
  dsimp only
  repeat' first | rfl | split

theorem choose_heap {width : Nat} (state : StackState width) : (chooseRaw state).1.store.heap=state.store.heap := by
  unfold chooseRaw
  dsimp only
  repeat' first | rfl | split

theorem choose_work {width : Nat} (state : StackState width) : (chooseProfile state).2≤40 := by
  unfold chooseProfile
  dsimp only [instructionWork]
  repeat' first | omega | (split <;> try dsimp only)

theorem decision_reference {width : Nat} (heap : Word width → Word width) (frame : Frame width) :
    decision (WordHashErasedResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame)=
      WordHashErasedProducer.select heap frame := by
  simp [decision,WordHashErasedProducer.select,WordHashErasedWordProgram.test,
    WordHashErasedWordProgram.evaluate,WordHashWordProgram.contextGet]
  repeat' first | rfl | (split <;> try simp_all only [])

def innerRaw {width : Nat} (frame : Frame width) (state : StackState width) :=
  chooseRaw (WordHashInteriorFrame.normalizeRaw frame state).1

def innerProfile {width : Nat} (frame : Frame width) (state : StackState width) :=
  let normalized:=WordHashInteriorFrame.normalizeProfile frame state
  let chosen:=chooseProfile normalized.1.1
  (chosen.1,normalized.2+chosen.2+1)

theorem inner_erasure {width : Nat} (frame : Frame width) (state : StackState width) :
    innerRaw frame state=(innerProfile frame state).1 := by
  simp only [innerRaw,innerProfile,←WordHashInteriorFrame.normalize_erasure,←choose_erasure]

theorem inner_result {width : Nat} (heap : Word width → Word width) (frame : Frame width) (state : StackState width) :
    (innerRaw frame state).2=WordHashErasedProducer.select heap frame := by
  simp only [innerRaw,choose_result]
  have h:=WordHashInteriorFrame.output (WordHashResidentPreparation.emptyContext width)
    WordHashResidentLifecycle.normalizeCode frame state
  change decision (WordHashFlatCaller.decode (WordHashInteriorFrame.raw
    (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame state).1.store).active.frame=_
  rw [h]
  exact decision_reference heap frame

theorem inner_words {width : Nat} (frame : Frame width) (state : StackState width) : (innerRaw frame state).1.words=state.words := by
  rw [innerRaw,choose_words,WordHashInteriorFrame.normalize_words]

theorem inner_heap {width : Nat} (frame : Frame width) (state : StackState width) : (innerRaw frame state).1.store.heap=state.store.heap := by
  rw [innerRaw,choose_heap,WordHashInteriorFrame.normalize_heap]

theorem inner_work {width : Nat} (frame : Frame width) (state : StackState width) : (innerProfile frame state).2≤149 := by
  have hn:=WordHashResidentLifecycle.normalize_work (WordHashResidentPreparation.emptyContext width) frame
  have hc:=choose_work (WordHashInteriorFrame.normalizeProfile frame state).1.1
  unfold innerProfile
  dsimp only
  rw [WordHashInteriorFrame.normalize_work]
  omega

def raw {width : Nat} (frame : Frame width) (state : StackState width) : StackState width × Option (Word width) :=
  let saved:=WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
  let chosen:=innerRaw frame saved
  let result:=chosen.2
  (WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1,result)

def profile {width : Nat} (frame : Frame width) (state : StackState width) :=
  let saved:=WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
  let chosen:=innerProfile frame saved.1
  let result:=chosen.1.2
  let out:=WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1.1
  ((out.1,result),saved.2+chosen.2+out.2+2)

theorem erasure {width : Nat} (frame : Frame width) (state : StackState width) : raw frame state=(profile frame state).1 := by
  simp only [raw,profile,←WordHashInteriorUnlinkCost.run_erasure,←inner_erasure]

theorem result {width : Nat} (heap : Word width → Word width) (frame : Frame width) (state : StackState width) :
    (raw frame state).2=WordHashErasedProducer.select heap frame := inner_result heap frame _

theorem restored_state {width : Nat} (frame : Frame width) (state : StackState width) :
    (raw frame state).1.store=state.store ∧ (raw frame state).1.words=state.words := by
  let saved:=WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
  let chosen:=innerRaw frame saved
  have hs : chosen.1.words=WordHashCallerLayout.locations.map state.store.registers++state.words := by
    simp only [chosen,saved,inner_words,WordHashInteriorRegisterStack.save_output]
  have hr:=WordHashInteriorRegisterStack.restore_complete chosen.1 state.store.registers state.words hs
  have hh : chosen.1.store.heap=state.store.heap := by
    simp only [chosen,saved,inner_heap,WordHashInteriorRegisterStack.save_output]
  exact ⟨WordHashInteriorCandidate.store_ext _ _ hr.1 (hr.2.2.trans hh),hr.2.1⟩

theorem store {width : Nat} (frame : Frame width) (state : StackState width) : (raw frame state).1.store=state.store := (restored_state frame state).1
theorem words {width : Nat} (frame : Frame width) (state : StackState width) : (raw frame state).1.words=state.words := (restored_state frame state).2

theorem work {width : Nat} (frame : Frame width) (state : StackState width) : (profile frame state).2≤1280 := by
  have hs:=WordHashInteriorRegisterStack.save_work state
  have hc:=inner_work frame (WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state).1
  have hr:=WordHashInteriorRegisterStack.restore_work
    (innerProfile frame (WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state).1).1.1
  unfold profile
  dsimp only
  omega

theorem reference_minimum {width : Nat} (heap : Word width → Word width) (frame : Frame width) :
    12≤(WordHashResidentProducer.select heap frame).2 := by
  unfold WordHashResidentProducer.select
  dsimp only
  repeat' first | omega | (split <;> try dsimp only)

theorem work_comparison {width : Nat} (heap : Word width → Word width) (frame : Frame width) (state : StackState width) :
    (profile frame state).2≤128*(WordHashResidentProducer.select heap frame).2 := by
  have h:=work frame state
  have hm:=reference_minimum heap frame
  omega

end DynamicLexBFS.WordHashInteriorSelector
