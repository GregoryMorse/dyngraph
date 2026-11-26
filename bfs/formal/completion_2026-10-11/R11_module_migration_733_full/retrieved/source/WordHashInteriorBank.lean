module
public import WordHashInteriorKernels

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorBank
open WordHashLookupPacket WordHashFlatControl
open WordHashControlFrames (live)
open WordHashFlatCaller (Store)
open WordHashInteriorStore (context machine)

def hashed {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) : Store width :=
  WordHashInteriorHash.prepare reg (WordHashMaterializedSetup.prepared limit frame destination heap scratch fuel value next)

theorem hashed_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) :
    context (hashed limit frame destination heap scratch fuel value next reg)=
      (WordHashMaterializedBank.hashed limit frame destination heap scratch fuel value next reg).context ∧
    machine (hashed limit frame destination heap scratch fuel value next reg)=
      (WordHashMaterializedBank.hashed limit frame destination heap scratch fuel value next reg).machine := by
  unfold hashed
  rw [WordHashInteriorHash.context_prepare,WordHashInteriorHash.machine_prepare]
  unfold WordHashMaterializedBank.hashed WordHashMaterializedSetup.assemble
  exact ⟨rfl,rfl⟩

def put {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) : WordHashWordProgram.Machine width × Word width :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  let out:=WordHashInteriorKernels.put value ready
  (machine out,WordHashInteriorLookup.fuel out)

theorem put_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) :
    put limit frame destination heap scratch key value=WordHashMaterializedBank.put limit frame destination heap scratch key value := by
  have h:=hashed_equal limit frame destination heap scratch (live frame destination) key (word width 0) .value
  simp only [put,WordHashInteriorKernels.put_refinement,h.1,h.2,WordHashMaterializedBank.put]

def query {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) : WordHashWordProgram.Machine width × Word width :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  let out:=WordHashInteriorLookup.query ready
  (machine out,WordHashInteriorLookup.fuel out)

theorem query_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    query limit frame destination heap scratch key=WordHashMaterializedBank.query limit frame destination heap scratch key := by
  have h:=hashed_equal limit frame destination heap scratch (live frame destination) key (word width 0) .value
  have hr:=WordHashInteriorLookup.query_refinement (hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value)
  simp only [query,hr.1,hr.2.1,h.1,h.2,WordHashMaterializedBank.query]

def unlink {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) : WordHashHeapPut.State width :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  WordHashWordInsert.result (machine (WordHashInteriorKernels.unlinkChain ready))

theorem unlink_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    unlink limit frame destination heap scratch key=WordHashMaterializedBank.unlink limit frame destination heap scratch key := by
  have h:=hashed_equal limit frame destination heap scratch (live frame destination) key (word width 0) .value
  simp only [unlink,WordHashInteriorKernels.unlink_chain_machine,h.1,h.2,WordHashMaterializedBank.unlink]

def plant {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) : WordHashHeapPut.State width :=
  let ready:=hashed limit frame destination heap scratch key value location .fuel
  WordHashWordInsert.result (machine (WordHashInteriorStore.run WordHashWordPlant.code ready))

theorem plant_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) :
    plant limit frame destination heap scratch location key value=WordHashMaterializedBank.plant limit frame destination heap scratch location key value := by
  have h:=hashed_equal limit frame destination heap scratch key value location .fuel
  simp only [plant,WordHashInteriorStore.machine_run,h.1,h.2,WordHashMaterializedBank.plant]

def close {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) : WordHashHeapPut.State width :=
  let ready:=WordHashMaterializedSetup.prepared limit frame destination heap scratch (live frame destination) (word width 0) (word width 0)
  WordHashWordInsert.result (machine (WordHashInteriorStore.run WordHashWordPlant.closeCode ready))

theorem close_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) :
    close limit frame destination heap scratch=WordHashMaterializedBank.close limit frame destination heap scratch := by rfl

def refresh {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) (scratch : Packet width) : Frame width :=
  WordHashInteriorPorts.refresh frame destination bank scratch

theorem refresh_equal {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) (scratch : Packet width) :
    refresh frame destination bank scratch=WordHashMaterializedBank.refresh frame destination bank scratch :=
  WordHashInteriorPorts.refresh_equal frame destination bank scratch

theorem put_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) :
    put limit frame destination heap scratch key value=((WordHashABIBank.put limit frame destination heap scratch key value).machine,
      (WordHashABIBank.put limit frame destination heap scratch key value).remaining) := by
  rw [put_equal]
  exact WordHashMaterializedBank.put_erasure limit frame destination heap scratch key value

theorem query_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    query limit frame destination heap scratch key=((WordHashABIBank.query limit frame destination heap scratch key).machine,
      (WordHashABIBank.query limit frame destination heap scratch key).remaining) := by
  rw [query_equal]
  exact WordHashMaterializedBank.query_erasure limit frame destination heap scratch key

theorem unlink_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    unlink limit frame destination heap scratch key=(WordHashABIBank.unlink limit frame destination heap scratch key).bank := by
  rw [unlink_equal]
  exact WordHashMaterializedBank.unlink_erasure limit frame destination heap scratch key

theorem plant_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) :
    plant limit frame destination heap scratch location key value=(WordHashABIBank.plant limit frame destination heap scratch location key value).bank := by
  rw [plant_equal]
  exact WordHashMaterializedBank.plant_erasure limit frame destination heap scratch location key value

theorem close_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) :
    close limit frame destination heap scratch=(WordHashABIBank.close limit frame destination heap scratch).bank := by
  rw [close_equal]
  exact WordHashMaterializedBank.close_erasure limit frame destination heap scratch

theorem refresh_erasure {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width) (scratch : Packet width) :
    refresh frame destination bank scratch=(WordHashABIBank.refresh frame destination bank scratch).1 := by
  rw [refresh_equal]
  exact WordHashMaterializedBank.refresh_erasure frame destination bank scratch
end DynamicLexBFS.WordHashInteriorBank
