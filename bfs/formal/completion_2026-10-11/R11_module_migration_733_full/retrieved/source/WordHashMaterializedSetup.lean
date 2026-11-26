module
public import WordHashCallerIngress
public import WordHashFlatABI

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashMaterializedSetup
open WordHashLookupPacket WordHashFlatControl
def source {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) : WordHashCallerIngress.Input width := ⟨limit,frame,heap,scratch,fuel,value,next⟩
def registers {width : Nat} (limit : Word width) (frame : Frame width) (heap : Word width → Word width)
    (scratch : Packet width) (fuel value next : Word width) : WordHashFlatCaller.Store width :=
  WordHashCallerIngress.initializeStore (source limit frame heap scratch fuel value next)
def initial {width : Nat} (limit : Word width) (frame : Frame width) (_destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) : WordHashCallerIR.State width :=
  WordHashFlatCaller.decode (registers limit frame heap scratch fuel value next)
theorem initial_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    initial limit frame destination heap scratch fuel value next=WordHashCallerSetup.initial limit frame destination heap scratch fuel value next :=
  (WordHashCallerIngress.initialized (source limit frame heap scratch fuel value next)).trans (by rfl)
theorem input_view {width : Nat} (limit : Word width) (frame : Frame width)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    WordHashFlatABI.view (WordHashFlatCaller.run WordHashCallerIR.argumentCode (registers limit frame heap scratch fuel value next))=
      WordHashABICallSetup.initial limit frame heap scratch fuel value next := by
  have h:=WordHashFlatCaller.run_refinement WordHashCallerIR.argumentCode (registers limit frame heap scratch fuel value next)
  simp only [registers,WordHashCallerIngress.initialized,source] at h
  exact (congrArg WordHashCallerIR.State.active h).trans (WordHashCallerSetup.loaded_initial limit frame false heap scratch fuel value next)
def prepared {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) : WordHashFlatCaller.Store width :=
  let incoming:=registers limit frame heap scratch fuel value next
  let loaded:=WordHashFlatCaller.run WordHashCallerIR.argumentCode incoming
  WordHashFlatABI.run (WordHashABICallSetup.program destination) loaded
def assemble {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) : WordHashErasedCallSetup.Ready width :=
  let out:=WordHashFlatABI.view (prepared limit frame destination heap scratch fuel value next)
  ⟨out.context,out.parameters,⟨out.packet,out.heap⟩⟩
theorem assemble_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    assemble limit frame destination heap scratch fuel value next=WordHashCallerSetup.assemble limit frame destination heap scratch fuel value next := by
  simp only [assemble,prepared,WordHashFlatABI.view_run,input_view,WordHashCallerSetup.assemble,WordHashCallerSetup.loaded_initial]
theorem assemble_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    let actual:=assemble limit frame destination heap scratch fuel value next
    let old:=WordHashABICallSetup.assemble limit frame destination heap scratch fuel value next
    actual.context=old.context ∧ actual.metadata=old.metadata ∧ actual.machine=old.machine := by
  rw [assemble_equal]
  exact WordHashCallerSetup.assemble_erasure limit frame destination heap scratch fuel value next
def charge {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) : Nat :=
  let input:=source limit frame heap scratch fuel value next
  let incoming:=registers limit frame heap scratch fuel value next
  let loaded:=WordHashFlatCaller.run WordHashCallerIR.argumentCode incoming
  (WordHashCallerIngress.charged input WordHashCallerIngress.program ⟨fun _=>word width 0,heap⟩).2+
    (WordHashFlatCaller.charged WordHashCallerIR.argumentCode incoming).2+
    (WordHashFlatABI.charged (WordHashABICallSetup.program destination) loaded).2+2
theorem charge_bound {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    charge limit frame destination heap scratch fuel value next≤351 := by
  have hi:=WordHashCallerIngress.initialize_work (source limit frame heap scratch fuel value next) (⟨fun _=>word width 0,heap⟩ : WordHashFlatCaller.Store width)
  have hp:=WordHashFlatCaller.work_bound WordHashCallerIR.argumentCode (registers limit frame heap scratch fuel value next)
  rw [WordHashCallerIR.transport_bounds.2.2.2.1] at hp
  have hs:=WordHashFlatABI.work_bound (WordHashABICallSetup.program destination)
    (WordHashFlatCaller.run WordHashCallerIR.argumentCode (registers limit frame heap scratch fuel value next))
  have he : WordHashMachineABI.bound (WordHashABICallSetup.program destination)=98:=by cases destination <;> rfl
  rw [he] at hs
  unfold charge
  dsimp only
  omega
end DynamicLexBFS.WordHashMaterializedSetup
