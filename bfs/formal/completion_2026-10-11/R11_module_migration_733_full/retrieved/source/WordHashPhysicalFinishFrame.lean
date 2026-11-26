module
public import WordHashPhysicalStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalFinishFrame
open WordHashLookupPacket (Word Packet word)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input Instruction)
open WordHashFlatCaller (Store)
open WordHashPhysicalStack (State)

theorem run_read_congr (width : Nat) (left right : Input width) (code : List Instruction)
    (reads : ∀ instruction∈code,WordHashCallerIngress.read left instruction.2=WordHashCallerIngress.read right instruction.2)
    (store : Store width) : WordHashCallerIngress.run left code store=WordHashCallerIngress.run right code store := by
  induction code generalizing store with
  | nil => rfl
  | cons instruction rest ih =>
    have first:=reads instruction (by simp)
    simp only [WordHashCallerIngress.run,first]
    exact ih (fun item member=>reads item (by simp [member])) _

theorem return_reads (width : Nat) (left right : Input width) (frame : left.frame=right.frame)
    (instruction : Instruction) (member : instruction∈WordHashCallerIngress.returnProgram) :
    WordHashCallerIngress.read left instruction.2=WordHashCallerIngress.read right instruction.2 := by
  unfold WordHashCallerIngress.returnProgram at member
  obtain ⟨location,atLocation,equal⟩:=List.mem_map.mp member
  subst instruction
  unfold WordHashCallerIngress.returnLocations at atLocation
  obtain ⟨field,_,equal⟩:=List.mem_map.mp atLocation
  subst location
  change WordHashFrameReadProgram.get left.frame field=WordHashFrameReadProgram.get right.frame field
  rw [frame]

theorem return_run_congr (width : Nat) (left right : Input width) (frame : left.frame=right.frame)
    (store : Store width) :
    WordHashCallerIngress.run left WordHashCallerIngress.returnProgram store=
      WordHashCallerIngress.run right WordHashCallerIngress.returnProgram store :=
  run_read_congr width left right _ (return_reads width left right frame) store

theorem output_congr (width : Nat) (leftLimit rightLimit : Word width) (leftPacket rightPacket : Packet width)
    (leftRaw rightRaw : Word width) (leftFrame rightFrame : Frame width) (frame : leftFrame=rightFrame)
    (state : State width) :
    WordHashPhysicalStep.output leftLimit leftPacket leftRaw leftFrame state=
      WordHashPhysicalStep.output rightLimit rightPacket rightRaw rightFrame state := by
  unfold WordHashPhysicalStep.output WordHashPhysicalCaller.ingress
  exact congrArg (fun store : Store width=>({state with store:=store} : State width))
    (return_run_congr width
    (WordHashMaterializedSetup.source leftLimit leftFrame state.store.heap leftPacket (word width 0) leftRaw (word width 0))
    (WordHashMaterializedSetup.source rightLimit rightFrame state.store.heap rightPacket (word width 0) rightRaw (word width 0))
    frame state.store)

theorem output_registers_congr (width : Nat) (leftLimit rightLimit : Word width) (leftPacket rightPacket : Packet width)
    (leftRaw rightRaw : Word width) (leftFrame rightFrame : Frame width) (frame : leftFrame=rightFrame)
    (left right : State width) (registers : left.store.registers=right.store.registers) :
    (WordHashPhysicalStep.output leftLimit leftPacket leftRaw leftFrame left).store.registers=
      (WordHashPhysicalStep.output rightLimit rightPacket rightRaw rightFrame right).store.registers := by
  let leftInput:=WordHashMaterializedSetup.source leftLimit leftFrame left.store.heap leftPacket (word width 0) leftRaw (word width 0)
  let rightInput:=WordHashMaterializedSetup.source rightLimit rightFrame right.store.heap rightPacket (word width 0) rightRaw (word width 0)
  have source:=return_run_congr width leftInput rightInput frame right.store
  exact (WordHashPhysicalCaller.ingress_registers leftInput WordHashCallerIngress.returnProgram
    left.store right.store registers).trans (congrArg (fun store : Store width=>store.registers) source)

theorem finish_registers_congr (width : Nat) (leftLimit rightLimit : Word width) (leftPacket rightPacket : Packet width)
    (leftRaw rightRaw : Word width) (leftFrame rightFrame : Frame width) (frame : leftFrame=rightFrame)
    (left right : State width) (registers : left.store.registers=right.store.registers) :
    (WordHashPhysicalStep.finish leftLimit leftPacket leftRaw leftFrame left).store.registers=
      (WordHashPhysicalStep.finish rightLimit rightPacket rightRaw rightFrame right).store.registers := by
  have output:=output_registers_congr width leftLimit rightLimit leftPacket rightPacket
    leftRaw rightRaw leftFrame rightFrame frame left right registers
  simpa only [WordHashPhysicalStep.finish,WordHashPhysicalCaller.raw_reference] using
    WordHashPhysicalCaller.run_registers WordHashCallerIR.commitCode _ _ output

theorem finish_frame_congr (width : Nat) (leftLimit rightLimit : Word width) (leftPacket rightPacket : Packet width)
    (leftRaw rightRaw : Word width) (leftFrame rightFrame : Frame width) (frame : leftFrame=rightFrame)
    (left right : State width) (registers : left.store.registers=right.store.registers) :
    (WordHashFlatABI.view (WordHashPhysicalStep.finish leftLimit leftPacket leftRaw leftFrame left).store).frame=
      (WordHashFlatABI.view (WordHashPhysicalStep.finish rightLimit rightPacket rightRaw rightFrame right).store).frame := by
  change WordHashCallerLayout.frameView _ .current=WordHashCallerLayout.frameView _ .current
  rw [finish_registers_congr width leftLimit rightLimit leftPacket rightPacket
    leftRaw rightRaw leftFrame rightFrame frame left right registers]

theorem finish_congr (width : Nat) (leftLimit rightLimit : Word width) (leftPacket rightPacket : Packet width)
    (leftRaw rightRaw : Word width) (leftFrame rightFrame : Frame width) (frame : leftFrame=rightFrame)
    (state : State width) :
    WordHashPhysicalStep.finish leftLimit leftPacket leftRaw leftFrame state=
      WordHashPhysicalStep.finish rightLimit rightPacket rightRaw rightFrame state :=
  congrArg (WordHashPhysicalCaller.raw WordHashCallerIR.commitCode)
    (output_congr width leftLimit rightLimit leftPacket rightPacket leftRaw rightRaw leftFrame rightFrame frame state)

end DynamicLexBFS.WordHashPhysicalFinishFrame
