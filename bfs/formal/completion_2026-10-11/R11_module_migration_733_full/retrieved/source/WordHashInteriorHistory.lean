module
public import WordHashInteriorStep
public import WordHashCallerHistory
public import WordHashMaterializedHistory

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorHistory
open WordHashLookupPacket WordHashFlatControl
abbrev Result (width : Nat) := WordHashCallerHistory.Result width
def run {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) : List (WordHashSeedProducerHistory.Input width) → Result width
  | [] => ⟨frame,heap⟩
  | (edit,raw)::rest =>
    let next:=WordHashInteriorStep.execute limit frame heap scratch edit raw
    run limit next.frame next.heap scratch rest
theorem run_equal {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    run limit frame heap scratch inputs=WordHashCallerHistory.run limit frame heap scratch inputs := by
  induction inputs generalizing frame heap with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    simp only [run,WordHashCallerHistory.run,WordHashInteriorStep.execute_equal,ih]
def initialRegisters {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) : WordHashFlatCaller.Store width :=
  let incoming:=WordHashMaterializedSetup.registers limit frame heap scratch (word width 0) initialRaw (word width 0)
  let initializedFrame:=WordHashErasedHistory.initializeWords initialRaw frame
  let input:=WordHashMaterializedSetup.source limit initializedFrame heap scratch (word width 0) initialRaw (word width 0)
  let returned:=WordHashCallerIngress.run input WordHashCallerIngress.returnProgram incoming
  WordHashFlatCaller.run WordHashCallerIR.returnCode returned
theorem initial_equal {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) :
    WordHashFlatCaller.decode (initialRegisters limit heap initialRaw frame scratch)=
      WordHashCallerIR.run WordHashCallerIR.returnCode (WordHashCallerHistory.initialPorts limit heap initialRaw frame scratch) := by
  simp only [initialRegisters,WordHashFlatCaller.run_refinement,WordHashCallerIngress.return_output,
    WordHashMaterializedSetup.registers,WordHashCallerIngress.initialized,WordHashMaterializedSetup.source,
    WordHashCallerHistory.initialPorts]
def start {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) : Result width :=
  let initialized:=WordHashFlatCaller.decode (initialRegisters limit heap initialRaw frame scratch)
  run limit initialized.active.frame initialized.active.heap scratch inputs
theorem start_equal {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    start limit heap initialRaw frame scratch inputs=WordHashCallerHistory.start limit heap initialRaw frame scratch inputs := by
  simp only [start,WordHashCallerHistory.start,initial_equal,run_equal]
-- Only the explicit root input/result/transfer programs, excluding seed/core.
def initialCharge {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) : Nat :=
  let input:=WordHashMaterializedSetup.source limit frame heap scratch (word width 0) initialRaw (word width 0)
  let incoming:=WordHashMaterializedSetup.registers limit frame heap scratch (word width 0) initialRaw (word width 0)
  let initializedFrame:=WordHashErasedHistory.initializeWords initialRaw frame
  let output:=WordHashMaterializedSetup.source limit initializedFrame heap scratch (word width 0) initialRaw (word width 0)
  let returned:=WordHashCallerIngress.run output WordHashCallerIngress.returnProgram incoming
  (WordHashCallerIngress.charged input WordHashCallerIngress.program ⟨fun _=>word width 0,heap⟩).2+
    (WordHashCallerIngress.charged output WordHashCallerIngress.returnProgram incoming).2+
    (WordHashFlatCaller.charged WordHashCallerIR.returnCode returned).2
theorem initial_charge_bound {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) : initialCharge limit heap initialRaw frame scratch≤330 := by
  have ht : ∀ state : WordHashFlatCaller.Store width,(WordHashFlatCaller.charged WordHashCallerIR.returnCode state).2≤46 := by
    intro state;have h:=WordHashFlatCaller.work_bound WordHashCallerIR.returnCode state;rw [WordHashCallerIR.return_bound] at h;exact h
  unfold initialCharge
  dsimp only
  rw [WordHashCallerIngress.initialize_work,WordHashCallerIngress.return_work]
  exact Nat.le_trans (Nat.add_le_add_left (ht _) (238+46)) (by decide)

theorem start_predecessor {width : Nat} (limit : Word width) (heap : Word width → Word width) (initialRaw : Word width)
    (frame : Frame width) (scratch : Packet width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    start limit heap initialRaw frame scratch inputs=WordHashMaterializedHistory.start limit heap initialRaw frame scratch inputs := by
  rw [start_equal,WordHashMaterializedHistory.start_equal]
end DynamicLexBFS.WordHashInteriorHistory
