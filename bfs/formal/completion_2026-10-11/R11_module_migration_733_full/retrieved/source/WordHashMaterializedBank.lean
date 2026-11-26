module
public import WordHashMaterializedSetup
public import WordHashErasedHashWork
public import WordHashErasedKernels

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashMaterializedBank
open WordHashLookupPacket WordHashFlatControl WordHashControlFrames
open WordHashWordProgram (Context Machine)
structure Ready (width : Nat) where
  context : Context width
  machine : Machine width
def hashed {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) : Ready width :=
  let assembled:=WordHashMaterializedSetup.assemble limit frame destination heap scratch fuel value next
  ⟨assembled.context,WordHashErasedHashWork.prepare assembled.metadata reg assembled.machine⟩
theorem hashed_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) :
    let actual:=hashed limit frame destination heap scratch fuel value next reg
    let old:=WordHashABIBank.hashed limit frame destination heap scratch fuel value next reg
    actual.context=old.context ∧ actual.machine=old.machine := by
  have h:=WordHashMaterializedSetup.assemble_erasure limit frame destination heap scratch fuel value next
  dsimp only at h
  simp only [hashed,WordHashABIBank.hashed,h.1,h.2.1,h.2.2,WordHashErasedHashWork.prepare_erasure]
  refine ⟨?_,?_⟩ <;> first | rfl | exact True.intro
def put {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) : Machine width × Word width :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  WordHashErasedKernels.put ready.context value ready.machine
theorem put_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) :
    put limit frame destination heap scratch key value=((WordHashABIBank.put limit frame destination heap scratch key value).machine,
      (WordHashABIBank.put limit frame destination heap scratch key value).remaining) := by
  have h:=hashed_erasure limit frame destination heap scratch (live frame destination) key (word width 0) .value
  simp only [put,WordHashABIBank.put,h.1,h.2,WordHashErasedKernels.put_erasure]
def query {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) : Machine width × Word width :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  WordHashErasedKernels.query ready.context ready.machine
theorem query_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    query limit frame destination heap scratch key=((WordHashABIBank.query limit frame destination heap scratch key).machine,
      (WordHashABIBank.query limit frame destination heap scratch key).remaining) := by
  have h:=hashed_erasure limit frame destination heap scratch (live frame destination) key (word width 0) .value
  simp only [query,WordHashABIBank.query,h.1,h.2,WordHashErasedKernels.query_erasure]
def unlink {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) : WordHashHeapPut.State width :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  WordHashWordInsert.result (WordHashErasedKernels.unlinkChain ready.context ready.machine)
theorem unlink_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    unlink limit frame destination heap scratch key=(WordHashABIBank.unlink limit frame destination heap scratch key).bank := by
  have h:=hashed_erasure limit frame destination heap scratch (live frame destination) key (word width 0) .value
  simp only [unlink,WordHashABIBank.unlink,h.1,h.2,WordHashErasedKernels.unlink_chain_erasure]
def plant {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) : WordHashHeapPut.State width :=
  let ready:=hashed limit frame destination heap scratch key value location .fuel
  WordHashWordInsert.result (WordHashErasedWordProgram.run ready.context WordHashWordPlant.code ready.machine)
theorem plant_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) :
    plant limit frame destination heap scratch location key value=(WordHashABIBank.plant limit frame destination heap scratch location key value).bank := by
  have h:=hashed_erasure limit frame destination heap scratch key value location .fuel
  simp only [plant,WordHashABIBank.plant,h.1,h.2,WordHashErasedWordProgram.run_erasure]
def close {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) : WordHashHeapPut.State width :=
  let assembled:=WordHashMaterializedSetup.assemble limit frame destination heap scratch (live frame destination) (word width 0) (word width 0)
  WordHashWordInsert.result (WordHashErasedWordProgram.run assembled.context WordHashWordPlant.closeCode assembled.machine)
theorem close_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) :
    close limit frame destination heap scratch=(WordHashABIBank.close limit frame destination heap scratch).bank := by
  have h:=WordHashMaterializedSetup.assemble_erasure limit frame destination heap scratch (live frame destination) (word width 0) (word width 0)
  dsimp only at h
  simp only [close,WordHashABIBank.close,h.1,h.2.2,WordHashErasedWordProgram.run_erasure]
def refresh {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) (scratch : Packet width) : Frame width :=
  let initial : WordHashMachineABI.Machine width:=
    ⟨⟨bank.headCount,bank.liveCount,scratch.pc,scratch.fuel⟩,
      ⟨scratch.pc,scratch.fuel,scratch.cursor,scratch.query⟩,⟨scratch.key,scratch.value⟩,scratch,frame,bank.memory⟩
  (WordHashErasedMachineABI.run (WordHashABIBank.refreshCode destination) initial).frame
theorem refresh_erasure {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) (scratch : Packet width) :
    refresh frame destination bank scratch=(WordHashABIBank.refresh frame destination bank scratch).1 := by
  simp only [refresh,WordHashABIBank.refresh,WordHashErasedMachineABI.run_erasure]
end DynamicLexBFS.WordHashMaterializedBank
