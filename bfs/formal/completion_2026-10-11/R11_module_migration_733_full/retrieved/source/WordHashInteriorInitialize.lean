module
public import WordHashInteriorPreparation
public import WordHashErasedHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorInitialize
open WordHashLookupPacket WordHashFlatControl
open WordHashInteriorUnlinkCost (StackState)

-- Initial seeding is unconditional, including narrow words. It does not call
-- the guarded resize candidate or accept a precomputed completed frame.
def seedCode : List WordHashInteriorCandidate.Instruction := [.inputRaw,.half,.twice,.odd]

def seed {width : Nat} (raw : Word width) (state : StackState width) : StackState width :=
  {state with store:=WordHashInteriorCandidate.run (word width 2) raw seedCode state.store}

def context {width : Nat} (state : StackState width) : WordHashWordProgram.Context width :=
  ⟨word width 2,state.store.registers (.parameter .salt),word width 0,word width 0⟩

def innerRaw {width : Nat} (raw : Word width) (frame : Frame width) (state : StackState width) :=
  let seeded:=seed raw state
  WordHashInteriorFrame.raw (context seeded) WordHashResidentLifecycle.initializeCode frame seeded

def innerProfile {width : Nat} (raw : Word width) (frame : Frame width) (state : StackState width) :=
  let seeded:=WordHashInteriorCandidate.charged (word width 2) raw seedCode state.store
  let input:={state with store:=seeded.1}
  let initialized:=WordHashInteriorFrame.profile (context input) WordHashResidentLifecycle.initializeCode frame input
  -- Context construction: one register read and three literal words.
  (initialized.1,seeded.2+initialized.2+5)

theorem inner_erasure {width : Nat} (raw : Word width) (frame : Frame width) (state : StackState width) :
    innerRaw raw frame state=(innerProfile raw frame state).1 := by
  simp only [innerRaw,innerProfile,seed,←WordHashInteriorCandidate.run_erasure,←WordHashInteriorFrame.erasure]

theorem inner_result {width : Nat} (raw : Word width) (frame : Frame width) (state : StackState width) :
    (innerRaw raw frame state).2=WordHashErasedHistory.initializeWords raw frame := by
  rw [innerRaw,WordHashInteriorFrame.result]
  rfl

theorem inner_words {width : Nat} (raw : Word width) (frame : Frame width) (state : StackState width) :
    (innerRaw raw frame state).1.words=state.words := rfl

theorem inner_heap {width : Nat} (raw : Word width) (frame : Frame width) (state : StackState width) :
    (innerRaw raw frame state).1.store.heap=state.store.heap := by
  rw [innerRaw,WordHashInteriorFrame.heap]
  exact WordHashInteriorCandidate.run_heap _ _ _ _

theorem inner_work {width : Nat} (raw : Word width) (frame : Frame width) (state : StackState width) :
    (innerProfile raw frame state).2=144 := by
  unfold innerProfile
  dsimp only
  rw [WordHashInteriorFrame.work,WordHashResidentLifecycle.initialize_work]
  rfl

def raw {width : Nat} (draw : Word width) (frame : Frame width) (state : StackState width) : StackState width × Frame width :=
  let saved:=WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
  let initialized:=innerRaw draw frame saved
  let result:=initialized.2
  (WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) initialized.1,result)

def profile {width : Nat} (draw : Word width) (frame : Frame width) (state : StackState width) :=
  let saved:=WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
  let initialized:=innerProfile draw frame saved.1
  let result:=initialized.1.2
  let restored:=WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.restoreCode WordHashCallerLayout.locations) initialized.1.1
  ((restored.1,result),saved.2+initialized.2+restored.2+2)

theorem erasure {width : Nat} (draw : Word width) (frame : Frame width) (state : StackState width) :
    raw draw frame state=(profile draw frame state).1 := by
  simp only [raw,profile,←WordHashInteriorUnlinkCost.run_erasure,←inner_erasure]

attribute [local irreducible] innerRaw

theorem result {width : Nat} (draw : Word width) (frame : Frame width) (state : StackState width) :
    (raw draw frame state).2=WordHashErasedHistory.initializeWords draw frame := inner_result draw frame _

theorem restored_state {width : Nat} (draw : Word width) (frame : Frame width) (state : StackState width) :
    (raw draw frame state).1.store=state.store ∧ (raw draw frame state).1.words=state.words := by
  let saved:=WordHashInteriorUnlinkCost.run (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state
  let initialized:=innerRaw draw frame saved
  have hs : initialized.1.words=WordHashCallerLayout.locations.map state.store.registers++state.words := by
    simp only [initialized,saved,inner_words,WordHashInteriorRegisterStack.save_output]
  have hr:=WordHashInteriorRegisterStack.restore_complete initialized.1 state.store.registers state.words hs
  have hh : initialized.1.store.heap=state.store.heap := by
    simp only [initialized,saved,inner_heap,WordHashInteriorRegisterStack.save_output]
  exact ⟨WordHashInteriorCandidate.store_ext _ _ hr.1 (hr.2.2.trans hh),hr.2.1⟩

theorem store {width : Nat} (draw : Word width) (frame : Frame width) (state : StackState width) :
    (raw draw frame state).1.store=state.store := (restored_state draw frame state).1

theorem words {width : Nat} (draw : Word width) (frame : Frame width) (state : StackState width) :
    (raw draw frame state).1.words=state.words := (restored_state draw frame state).2

theorem work {width : Nat} (draw : Word width) (frame : Frame width) (state : StackState width) :
    (profile draw frame state).2≤1175 := by
  have hs:=WordHashInteriorRegisterStack.save_work state
  have hi:=inner_work draw frame (WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state).1
  have hr:=WordHashInteriorRegisterStack.restore_work
    (innerProfile draw frame (WordHashInteriorUnlinkCost.charged (WordHashInteriorRegisterStack.saveCode WordHashCallerLayout.locations) state).1).1.1
  unfold profile
  dsimp only
  omega
end DynamicLexBFS.WordHashInteriorInitialize
