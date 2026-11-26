module
public import WordHashCallerIR
public import WordHashErasedCallSetup

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCallerSetup
open WordHashLookupPacket WordHashFlatControl
-- Arguments are the incoming source registers. Saved/returned banks here are
-- unused scratch contents, not an implicit executed save of the caller frame.
def initial {width : Nat} (limit : Word width) (frame : Frame width) (_destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) : WordHashCallerIR.State width :=
  let base:=WordHashABICallSetup.initial limit frame heap scratch fuel value next
  ⟨{base with inputs:=base.context},base.inputs,frame,scratch,frame⟩
theorem loaded_initial {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    (WordHashCallerIR.run WordHashCallerIR.argumentCode (initial limit frame destination heap scratch fuel value next)).active=
      WordHashABICallSetup.initial limit frame heap scratch fuel value next := by
  rw [WordHashCallerIR.argument_output];rfl
def assemble {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) : WordHashErasedCallSetup.Ready width :=
  let loaded:=WordHashCallerIR.run WordHashCallerIR.argumentCode (initial limit frame destination heap scratch fuel value next)
  let out:=WordHashErasedMachineABI.run (WordHashABICallSetup.program destination) loaded.active
  ⟨out.context,out.parameters,⟨out.packet,out.heap⟩⟩
theorem assemble_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    assemble limit frame destination heap scratch fuel value next=
      WordHashErasedCallSetup.assemble limit frame destination heap scratch fuel value next := by
  simp only [assemble,WordHashErasedCallSetup.assemble,loaded_initial]
theorem assemble_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    let actual:=assemble limit frame destination heap scratch fuel value next
    let old:=WordHashABICallSetup.assemble limit frame destination heap scratch fuel value next
    actual.context=old.context ∧ actual.metadata=old.metadata ∧ actual.machine=old.machine := by
  rw [assemble_equal]
  exact WordHashErasedCallSetup.assemble_erasure limit frame destination heap scratch fuel value next
-- Separate interpretation of the executed argument and callee-entry programs.
-- Interface ingress/output-port placement and remaining calls are not counted.
def charge {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) : Nat :=
  let state:=initial limit frame destination heap scratch fuel value next
  let loaded:=WordHashCallerIR.run WordHashCallerIR.argumentCode state
  (WordHashCallerIR.charged WordHashCallerIR.argumentCode state).2+
    (WordHashMachineABI.run (WordHashABICallSetup.program destination) loaded.active).2+1
theorem charge_bound {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    charge limit frame destination heap scratch fuel value next≤112 := by
  have hp:=WordHashCallerIR.work_bound WordHashCallerIR.argumentCode (initial limit frame destination heap scratch fuel value next)
  rw [WordHashCallerIR.transport_bounds.2.2.2.1] at hp
  have hs:=WordHashABICallSetup.program_work
    (WordHashCallerIR.run WordHashCallerIR.argumentCode (initial limit frame destination heap scratch fuel value next)).active destination
  unfold charge
  dsimp only
  omega
end DynamicLexBFS.WordHashCallerSetup
