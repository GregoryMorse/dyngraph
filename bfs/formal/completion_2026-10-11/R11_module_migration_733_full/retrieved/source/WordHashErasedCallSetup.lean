module
public import WordHashErasedMachineABI
public import WordHashABICallSetup

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashErasedCallSetup
open WordHashLookupPacket WordHashFlatControl
structure Ready (width : Nat) where
  context : WordHashWordProgram.Context width
  metadata : WordHashSeedMetadata.Params width
  machine : WordHashWordProgram.Machine width
def assemble {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) : Ready width :=
  let out:=WordHashErasedMachineABI.run (WordHashABICallSetup.program destination)
    (WordHashABICallSetup.initial limit frame heap scratch fuel value next)
  ⟨out.context,out.parameters,⟨out.packet,out.heap⟩⟩
theorem assemble_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    let actual:=assemble limit frame destination heap scratch fuel value next
    let old:=WordHashABICallSetup.assemble limit frame destination heap scratch fuel value next
    actual.context=old.context ∧ actual.metadata=old.metadata ∧ actual.machine=old.machine := by
  simp only [assemble,WordHashABICallSetup.assemble,WordHashErasedMachineABI.run_erasure]
  refine ⟨?_,?_,?_⟩ <;> first | rfl | exact True.intro
end DynamicLexBFS.WordHashErasedCallSetup
