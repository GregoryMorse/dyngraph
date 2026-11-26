module
public import WordHashCallerStep
public import WordHashErasedHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCallerHistory
open WordHashLookupPacket WordHashFlatControl
abbrev Result (width : Nat) := WordHashErasedHistory.Result width
def run {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) : List (WordHashSeedProducerHistory.Input width) → Result width
  | [] => ⟨frame,heap⟩
  | (edit,raw)::rest =>
    let next:=WordHashCallerStep.execute limit frame heap scratch edit raw
    run limit next.frame next.heap scratch rest
theorem run_equal {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    run limit frame heap scratch inputs=WordHashErasedHistory.run limit frame heap scratch inputs := by
  induction inputs generalizing frame heap with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    simp only [run,WordHashErasedHistory.run,WordHashCallerStep.execute_equal,ih]
def initialPorts {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) : WordHashCallerIR.State width :=
  let registers:=WordHashCallerSetup.initial limit frame false heap scratch (word width 0) initialRaw (word width 0)
  {registers with returned:=WordHashErasedHistory.initializeWords initialRaw frame}
def start {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) : Result width :=
  let initialized:=WordHashCallerIR.run WordHashCallerIR.returnCode (initialPorts limit heap initialRaw frame scratch)
  run limit initialized.active.frame initialized.active.heap scratch inputs
theorem start_equal {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    start limit heap initialRaw frame scratch inputs=WordHashErasedHistory.start limit heap initialRaw frame scratch inputs := by
  simp only [start,WordHashErasedHistory.start,WordHashCallerIR.return_output,initialPorts,
    WordHashCallerSetup.initial,WordHashABICallSetup.initial,run_equal]
theorem initial_transfer_bound {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) :
    (WordHashCallerIR.charged WordHashCallerIR.returnCode (initialPorts limit heap initialRaw frame scratch)).2≤46 := by
  have h:=WordHashCallerIR.work_bound WordHashCallerIR.returnCode (initialPorts limit heap initialRaw frame scratch)
  rw [WordHashCallerIR.return_bound] at h
  exact h
-- Separate trace of the executed save/normalize/restore-or-commit phases.
-- Bank source-port transfers and the rest of the update are not in this sum.
def movement {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) : List (WordHashSeedProducerHistory.Input width) → Nat
  | [] => 0
  | (edit,raw)::rest =>
    let next:=WordHashCallerStep.execute limit frame heap scratch edit raw
    (WordHashCallerStep.chargedResult limit frame heap scratch edit raw).2+
      movement limit next.frame next.heap scratch rest
theorem movement_bound {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    movement limit frame heap scratch inputs≤202*inputs.length := by
  induction inputs generalizing frame heap with
  | nil => exact Nat.le_refl _
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have h:=WordHashCallerStep.movement_bound limit frame heap scratch edit raw
    have ht:=ih (WordHashCallerStep.execute limit frame heap scratch edit raw).frame
      (WordHashCallerStep.execute limit frame heap scratch edit raw).heap
    simp only [movement,List.length_cons]
    omega
end DynamicLexBFS.WordHashCallerHistory
