module
public import WordHashInteriorPreparation
public import WordHashErasedResidentStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorLifecycle
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)

-- Five current input words, not a supplied birth decision.
def load {width : Nat} (current prepared : Frame width) (state : WordHashFlatCaller.Store width) :=
  let a:=WordHashFlatCaller.write state (.argument .start) current.tag
  let b:=WordHashFlatCaller.write a (.argument .capacity) current.source
  let c:=WordHashFlatCaller.write b (.parameter .bits) prepared.tag
  let d:=WordHashFlatCaller.write c (.parameter .salt) prepared.destination
  WordHashFlatCaller.write d (.argument .live) prepared.source

inductive Test where
  | oldMigrating | newMigrating | same | destination | source

def test {width : Nat} (state : WordHashFlatCaller.Store width) : Test → Bool
  | .oldMigrating => decide ((state.registers (.argument .start)).val=1)
  | .newMigrating => decide ((state.registers (.parameter .bits)).val=1)
  | .same => decide ((state.registers (.argument .live)).val=(state.registers (.argument .capacity)).val)
  | .destination => decide ((state.registers (.parameter .salt)).val=1)
  | .source => decide ((state.registers (.argument .live)).val=1)

def choose {width : Nat} (state : WordHashFlatCaller.Store width) : Option Bool :=
  if test state .oldMigrating then none else
    if test state .newMigrating then some (test state .destination) else
      if test state .same then none else some (test state .source)

def chooseWork {width : Nat} (state : WordHashFlatCaller.Store width) : Nat :=
  if test state .oldMigrating then 5 else
    if test state .newMigrating then 13 else
      if test state .same then 13 else 17

theorem choose_result {width : Nat} (current prepared : Frame width) (state : WordHashFlatCaller.Store width) :
    choose (load current prepared state)=WordHashErasedResidentStep.birthLane current (some prepared) := by
  simp [choose,load,test,WordHashFlatCaller.write,WordHashCallerLayout.write,
    WordHashErasedResidentStep.birthLane,unflag,decide_eq_true_eq]

theorem choose_work {width : Nat} (state : WordHashFlatCaller.Store width) : chooseWork state≤17 := by
  unfold chooseWork
  repeat' first | omega | split

def birthInnerRaw {width : Nat} (current prepared : Frame width) (state : StackState width) : StackState width × Option Bool :=
  let loaded:={state with store:=load current prepared state.store}
  (loaded,choose loaded.store)

def birthInnerProfile {width : Nat} (current prepared : Frame width) (state : StackState width) :=
  let loaded:={state with store:=load current prepared state.store}
  -- Five source reads/writes, option/result construction, executed comparisons.
  ((loaded,choose loaded.store),16+chooseWork loaded.store+2)

theorem birth_inner_erasure {width : Nat} (current prepared : Frame width) (state : StackState width) :
    birthInnerRaw current prepared state=(birthInnerProfile current prepared state).1 := rfl

theorem birth_inner_result {width : Nat} (current prepared : Frame width) (state : StackState width) :
    (birthInnerRaw current prepared state).2=WordHashErasedResidentStep.birthLane current (some prepared) := choose_result _ _ _

theorem birth_inner_words {width : Nat} (current prepared : Frame width) (state : StackState width) :
    (birthInnerRaw current prepared state).1.words=state.words := rfl

theorem birth_inner_heap {width : Nat} (current prepared : Frame width) (state : StackState width) :
    (birthInnerRaw current prepared state).1.store.heap=state.store.heap := rfl

theorem birth_inner_work {width : Nat} (current prepared : Frame width) (state : StackState width) :
    (birthInnerProfile current prepared state).2≤35 := by
  have h:=choose_work (load current prepared state.store)
  change 16+chooseWork (load current prepared state.store)+2≤35
  omega

def birthRaw {width : Nat} (current : Frame width) (prepared : Option (Frame width)) (state : StackState width) : StackState width × Option Bool :=
  match prepared with
  | none => (state,none)
  | some next =>
    let saved:=WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
    let chosen:=birthInnerRaw current next saved
    let result:=chosen.2
    (WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1,result)

def birthProfile {width : Nat} (current : Frame width) (prepared : Option (Frame width)) (state : StackState width) :=
  match prepared with
  | none => ((state,none),2)
  | some next =>
    let saved:=WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
    let chosen:=birthInnerProfile current next saved.1
    let result:=chosen.1.2
    let restored:=WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) chosen.1.1
    ((restored.1,result),saved.2+chosen.2+restored.2+3)

theorem birth_erasure {width : Nat} (current : Frame width) (prepared : Option (Frame width)) (state : StackState width) :
    birthRaw current prepared state=(birthProfile current prepared state).1 := by
  cases prepared <;> simp only [birthRaw,birthProfile,←WordHashInteriorUnlinkCost.run_erasure,←birth_inner_erasure]

theorem birth_result {width : Nat} (current : Frame width) (prepared : Option (Frame width)) (state : StackState width) :
    (birthRaw current prepared state).2=WordHashErasedResidentStep.birthLane current prepared := by
  cases prepared <;> simp only [birthRaw,WordHashErasedResidentStep.birthLane,birth_inner_result]

theorem birth_restored {width : Nat} (current : Frame width) (prepared : Option (Frame width)) (state : StackState width) :
    (birthRaw current prepared state).1.store=state.store ∧ (birthRaw current prepared state).1.words=state.words := by
  cases prepared with
  | none => exact ⟨rfl,rfl⟩
  | some next =>
    let saved:=WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
    let chosen:=birthInnerRaw current next saved
    have hs : chosen.1.words=WordHashCallerLayout.locations.map state.store.registers++state.words := by
      simp only [chosen,saved,birth_inner_words,WordHashInteriorRegisterStack.save_output]
    have hr:=WordHashInteriorRegisterStack.restore_complete chosen.1 state.store.registers state.words hs
    have hh : chosen.1.store.heap=state.store.heap := by
      simp only [chosen,saved,birth_inner_heap,WordHashInteriorRegisterStack.save_output]
    exact ⟨WordHashInteriorCandidate.store_ext _ _ hr.1 (hr.2.2.trans hh),hr.2.1⟩

theorem birth_store {width : Nat} (current : Frame width) (prepared : Option (Frame width)) (state : StackState width) :
    (birthRaw current prepared state).1.store=state.store := (birth_restored current prepared state).1

theorem birth_words {width : Nat} (current : Frame width) (prepared : Option (Frame width)) (state : StackState width) :
    (birthRaw current prepared state).1.words=state.words := (birth_restored current prepared state).2

theorem birth_work {width : Nat} (current : Frame width) (prepared : Option (Frame width)) (state : StackState width) :
    (birthProfile current prepared state).2≤1067 := by
  cases prepared with
  | none => change 2≤1067;decide
  | some next =>
    have hs:=WordHashInteriorRegisterStack.save_work state
    have hc:=birth_inner_work current next (WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state).1
    have hr:=WordHashInteriorRegisterStack.restore_work
      (birthInnerProfile current next (WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state).1).1.1
    unfold birthProfile
    dsimp only
    omega

theorem birth_comparison {width : Nat} (current : Frame width) (prepared : Option (Frame width)) (state : StackState width) :
    (birthProfile current prepared state).2≤1024*(WordHashABIResidentStep.birthLane current prepared).2 := by
  have h:=birth_work current prepared state
  have hm : 2≤(WordHashABIResidentStep.birthLane current prepared).2 := by
    cases prepared <;> simp only [WordHashABIResidentStep.birthLane]
    repeat' first | omega | split
  omega

def metadataRaw {width : Nat} (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool) (state : StackState width) :=
  let saved:=WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
  let applied:=WordHashInteriorFrame.raw ⟨params.bits,params.salt,word width 0,word width 0⟩ (WordHashResidentLifecycle.metadataCode lane) frame saved
  let result:=applied.2
  (WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) applied.1,result)

def metadataProfile {width : Nat} (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool) (state : StackState width) :=
  let saved:=WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
  let applied:=WordHashInteriorFrame.profile ⟨params.bits,params.salt,word width 0,word width 0⟩ (WordHashResidentLifecycle.metadataCode lane) frame saved.1
  let result:=applied.1.2
  let restored:=WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) applied.1.1
  -- Four context words and composition/result extraction are charged.
  ((restored.1,result),saved.2+applied.2+restored.2+8)

theorem metadata_erasure {width : Nat} (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool) (state : StackState width) :
    metadataRaw frame params lane state=(metadataProfile frame params lane state).1 := by
  simp only [metadataRaw,metadataProfile,←WordHashInteriorUnlinkCost.run_erasure,←WordHashInteriorFrame.erasure]

theorem metadata_result {width : Nat} (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool) (state : StackState width) :
    (metadataRaw frame params lane state).2=WordHashErasedResidentIR.run ⟨params.bits,params.salt,word width 0,word width 0⟩
      (WordHashResidentLifecycle.metadataCode lane) frame := WordHashInteriorFrame.result _ _ _ _

theorem metadata_restored {width : Nat} (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool) (state : StackState width) :
    (metadataRaw frame params lane state).1.store=state.store ∧ (metadataRaw frame params lane state).1.words=state.words := by
  let saved:=WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
  let applied:=WordHashInteriorFrame.raw ⟨params.bits,params.salt,word width 0,word width 0⟩ (WordHashResidentLifecycle.metadataCode lane) frame saved
  have hs : applied.1.words=WordHashCallerLayout.locations.map state.store.registers++state.words := by
    simp only [applied,saved,WordHashInteriorFrame.words,WordHashInteriorRegisterStack.save_output]
  have hr:=WordHashInteriorRegisterStack.restore_complete applied.1 state.store.registers state.words hs
  have hh : applied.1.store.heap=state.store.heap := by
    simp only [applied,saved,WordHashInteriorFrame.heap,WordHashInteriorRegisterStack.save_output]
  exact ⟨WordHashInteriorCandidate.store_ext _ _ hr.1 (hr.2.2.trans hh),hr.2.1⟩

theorem metadata_work {width : Nat} (frame : Frame width) (params : WordHashSeedMetadata.Params width) (lane : Bool) (state : StackState width) :
    (metadataProfile frame params lane state).2≤1116 := by
  have hs:=WordHashInteriorRegisterStack.save_work state
  have hr:=WordHashInteriorRegisterStack.restore_work
    (WordHashInteriorFrame.profile ⟨params.bits,params.salt,word width 0,word width 0⟩ (WordHashResidentLifecycle.metadataCode lane) frame
      (WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state).1).1.1
  unfold metadataProfile
  dsimp only
  rw [WordHashInteriorFrame.work,WordHashResidentLifecycle.metadata_work]
  omega

def installRaw {width : Nat} (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool) (state : StackState width) : StackState width × Frame width :=
  match creation,made with
  | some lane,some pair => metadataRaw frame pair.1 lane state
  | _,_ => (state,frame)

def installProfile {width : Nat} (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool) (state : StackState width) :=
  match creation,made with
  | some lane,some pair =>
    let applied:=metadataProfile frame pair.1 lane state
    (applied.1,applied.2+4)
  | _,_ => ((state,frame),19)

theorem install_erasure {width : Nat} (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool) (state : StackState width) :
    installRaw frame made creation state=(installProfile frame made creation state).1 := by
  cases creation <;> cases made <;> simp only [installRaw,installProfile,metadata_erasure]

theorem install_result {width : Nat} (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool) (state : StackState width) :
    (installRaw frame made creation state).2=WordHashErasedResidentStep.install frame made creation := by
  cases creation <;> cases made <;> simp only [installRaw,WordHashErasedResidentStep.install,metadata_result]

theorem install_store {width : Nat} (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool) (state : StackState width) :
    (installRaw frame made creation state).1.store=state.store := by
  cases creation <;> cases made <;> simp only [installRaw]
  exact (metadata_restored _ _ _ _).1

theorem install_words {width : Nat} (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool) (state : StackState width) :
    (installRaw frame made creation state).1.words=state.words := by
  cases creation <;> cases made <;> simp only [installRaw]
  exact (metadata_restored _ _ _ _).2

theorem install_work {width : Nat} (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool) (state : StackState width) :
    (installProfile frame made creation state).2≤1120 := by
  cases creation with
  | none => cases made <;> (change 19≤1120;decide)
  | some lane => cases made with
    | none => change 19≤1120;decide
    | some pair =>
      have h:=metadata_work frame pair.1 lane state
      change (metadataProfile frame pair.1 lane state).2+4≤1120
      omega

theorem install_comparison {width : Nat} (frame : Frame width) (made : Option (WordHashResidentProducer.Made width)) (creation : Option Bool) (state : StackState width) :
    (installProfile frame made creation state).2≤1024*(WordHashABIResidentStep.install frame made creation).2 := by
  have h:=install_work frame made creation state
  have hm : 2≤(WordHashABIResidentStep.install frame made creation).2 := by
    cases creation <;> cases made <;> simp only [WordHashABIResidentStep.install]
    repeat' first | omega | split
  omega
end DynamicLexBFS.WordHashInteriorLifecycle
