module
public import WordHashCommonBackendRAMPreparationCore

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMPreparationProgram
open WordHashLookupPacket (Word word)
open WordHashCommonBackendRAMOutputMachine (Wide Registers data_width)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)

-- C02-B/B2: four additional fixed RAM words survive canonical frame snapshots.
structure Saved (dataWidth : Nat) where
  presence : Wide dataWidth
  bits : Wide dataWidth
  salt : Wide dataWidth
  capacity : Wide dataWidth

structure State (dataWidth : Nat) where
  core : WordHashCommonBackendRAMOutputMachine.State dataWidth
  saved : Saved dataWidth

inductive Slot where
  | presence | bits | salt | capacity

def fields : List Slot := [.presence,.bits,.salt,.capacity]

def put {dataWidth : Nat} (saved : Saved dataWidth) (slot : Slot) (value : Wide dataWidth) : Saved dataWidth :=
  match slot with
  | .presence => {saved with presence:=value}
  | .bits => {saved with bits:=value}
  | .salt => {saved with salt:=value}
  | .capacity => {saved with capacity:=value}

def operand (dataWidth : Nat) (present : Bool) (slot : Slot) (state : State dataWidth) : Wide dataWidth :=
  match slot with
  | .presence => word _ (if present then 1 else 0)
  | .bits => state.core.output.frame.firstBits
  | .salt => state.core.output.frame.firstSalt
  | .capacity => state.core.output.frame.newCapacity

-- One assignment to a fixed word register; no allocation or logical decoding.
def move (dataWidth : Nat) (present : Bool) (slot : Slot) (state : State dataWidth) : State dataWidth :=
  {state with saved:=put state.saved slot (operand dataWidth present slot state)}

def save (dataWidth : Nat) (present : Bool) : List Slot→State dataWidth→State dataWidth
  | [],state => state
  | slot::rest,state => save dataWidth present rest (move dataWidth present slot state)

def saveProfile (dataWidth : Nat) (present : Bool) : List Slot→State dataWidth→State dataWidth×Nat
  | [],state => (state,0)
  | slot::rest,state => let later:=saveProfile dataWidth present rest (move dataWidth present slot state)
      (later.1,1+later.2)

def expectedSaved (dataWidth : Nat) (present : Bool) (registers : Registers dataWidth) : Saved dataWidth :=
  ⟨word _ (if present then 1 else 0),registers.frame.firstBits,registers.frame.firstSalt,registers.frame.newCapacity⟩

def SavedAgreement (dataWidth : Nat) (actual : Saved dataWidth)
    (expected : Option (WordHashResidentProducer.Made dataWidth)) : Prop :=
  match expected with
  | none => actual.presence=word _ 0
  | some made => actual.presence=word _ 1 ∧
      actual.bits=WordHashCommonWord.embed (data_width dataWidth) made.1.bits ∧
      actual.salt=WordHashCommonWord.embed (data_width dataWidth) made.1.salt ∧
      actual.capacity=WordHashCommonWord.embed (data_width dataWidth) made.2

structure Program (dataWidth : Nat) where
  present : Bool
  body : WordHashCommonBackendRAMWordTransfer.Program dataWidth

def code (dataWidth : Nat) (base limit : Word dataWidth) (present : Bool) : Program dataWidth :=
  ⟨present,WordHashCommonBackendRAMPreparationCore.code dataWidth base limit present⟩

def run {dataWidth : Nat} (instructions : Program dataWidth) (state : State dataWidth) : State dataWidth×Bool :=
  let preserved:=save dataWidth instructions.present fields state
  let actual:=WordHashCommonBackendRAMWordTransfer.run instructions.body preserved.core
  (⟨actual.1,preserved.saved⟩,actual.2)

def profile {dataWidth : Nat} (instructions : Program dataWidth) (state : State dataWidth) : (State dataWidth×Bool)×Nat :=
  let preserved:=saveProfile dataWidth instructions.present fields state
  let actual:=WordHashCommonBackendRAMWordTransfer.profile instructions.body preserved.1.core
  ((⟨actual.1.1,preserved.1.saved⟩,actual.1.2),preserved.2+actual.2)

theorem save_erasure (dataWidth : Nat) (present : Bool) (slots : List Slot) (state : State dataWidth) :
    (saveProfile dataWidth present slots state).1=save dataWidth present slots state := by
  induction slots generalizing state with
  | nil => rfl
  | cons slot rest ih => exact ih _

theorem save_correct (dataWidth : Nat) (present : Bool) (state : State dataWidth) :
    saveProfile dataWidth present fields state=(⟨state.core,expectedSaved dataWidth present state.core.output⟩,4) := by
  rfl

theorem saved_agrees (dataWidth : Nat) (before : WordHashCommonBackendRAMOutputMachine.State dataWidth×Bool)
    (expected : Live dataWidth×Option (WordHashResidentProducer.Made dataWidth))
    (same : WordHashCommonBackendRAMCandidateView.Agreement dataWidth before expected) :
    SavedAgreement dataWidth (expectedSaved dataWidth before.2 before.1.output) expected.2 := by
  cases option : expected.2 with
  | none =>
    have flag : before.2=false := by simpa only [option] using same.2
    simp only [SavedAgreement,option,expectedSaved,flag,Bool.false_eq_true,ite_false]
  | some made =>
    have payload:=same.2
    simp only [option] at payload
    exact ⟨by simp only [expectedSaved,payload.1,ite_true],payload.2⟩

theorem erasure (dataWidth : Nat) (instructions : Program dataWidth) (state : State dataWidth) :
    (profile instructions state).1=run instructions state := by
  simp only [profile,run,save_correct,←save_erasure dataWidth instructions.present fields state,
    save_correct,WordHashCommonBackendRAMWordTransfer.erasure]

theorem profile_refines (dataWidth : Nat) (base limit supply : Word dataWidth) (present : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth) (scratch : Saved dataWidth)
    (supplyWord : present=true→registers.frame.newCapacity=WordHashCommonWord.embed (data_width dataWidth) supply) :
    WordHashCommonBackendRAMFrameReturnCost.Agreement dataWidth
      ((profile (code dataWidth base limit present) ⟨⟨state.val,registers⟩,scratch⟩).1.1.core,
        (profile (code dataWidth base limit present) ⟨⟨state.val,registers⟩,scratch⟩).1.2)
      (WordHashCommonBackendCPUFramePreparation.run dataWidth base limit (if present then some supply else none) state valid) ∧
    (profile (code dataWidth base limit present) ⟨⟨state.val,registers⟩,scratch⟩).1.1.saved=expectedSaved dataWidth present registers ∧
    (profile (code dataWidth base limit present) ⟨⟨state.val,registers⟩,scratch⟩).2≤
      WordHashCommonBackendCPUFramePreparation.charge dataWidth base limit (if present then some supply else none) state valid+88 := by
  have actual:=WordHashCommonBackendRAMPreparationCore.profile_refines dataWidth base limit supply present state valid registers supplyWord
  simp only [profile,code,save_correct]
  exact ⟨actual.1,rfl,by have bound:=actual.2;omega⟩

theorem correct_cost (dataWidth : Nat) (base limit supply : Word dataWidth) (present : Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) (registers : Registers dataWidth) (scratch : Saved dataWidth)
    (hword : 7<2^dataWidth)
    (supplyWord : present=true→registers.frame.newCapacity=WordHashCommonWord.embed (data_width dataWidth) supply) :
    WordHashCommonBackendRAMFrameReturnCost.Agreement dataWidth
      ((run (code dataWidth base limit present) ⟨⟨state.val,registers⟩,scratch⟩).1.core,
        (run (code dataWidth base limit present) ⟨⟨state.val,registers⟩,scratch⟩).2)
      (WordHashCommonBackendCPUFramePreparation.run dataWidth base limit (if present then some supply else none) state valid) ∧
    (run (code dataWidth base limit present) ⟨⟨state.val,registers⟩,scratch⟩).1.saved=expectedSaved dataWidth present registers ∧
    (profile (code dataWidth base limit present) ⟨⟨state.val,registers⟩,scratch⟩).2≤WordHashCommonBackendCPUFramePreparation.bound+88 := by
  have actual:=profile_refines dataWidth base limit supply present state valid registers scratch supplyWord
  rw [erasure] at actual
  have uniform:=WordHashCommonBackendRAMPreparationCore.correct_cost dataWidth base limit supply present state valid registers hword supplyWord
  refine ⟨actual.1,actual.2.1,?_⟩
  simp only [profile,code,save_correct]
  have bound:=uniform.2
  omega

end DynamicLexBFS.WordHashCommonBackendRAMPreparationProgram
