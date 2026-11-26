import WordHashMaterializedBank
set_option autoImplicit false
namespace DynamicLexBFS.WordHashMaterializedTraceBank
open WordHashLookupPacket WordHashFlatControl WordHashControlFrames
open WordHashWordProgram (Context Machine)
-- Annotation-only trace record: these are the actual setup arguments.
-- Heap snapshots and the trace are not allocated by CallerHistory runtime.
structure Call (width : Nat) where
  limit : Word width
  frame : Frame width
  destination : Bool
  heap : Word width → Word width
  scratch : Packet width
  fuel : Word width
  value : Word width
  next : Word width
def surcharge {width : Nat} (call : Call width) : Nat :=
  WordHashMaterializedSetup.charge call.limit call.frame call.destination call.heap call.scratch call.fuel call.value call.next

theorem surcharge_bound {width : Nat} (call : Call width) : surcharge call≤351 :=
  WordHashMaterializedSetup.charge_bound call.limit call.frame call.destination call.heap call.scratch call.fuel call.value call.next

def traceCost {width : Nat} : List (Call width) → Nat
  | [] => 0
  | call::rest => surcharge call+traceCost rest

theorem trace_cost_bound {width : Nat} (trace : List (Call width)) : traceCost trace≤351*trace.length := by
  induction trace with
  | nil => exact Nat.le_refl _
  | cons call rest ih =>
    have hs:=surcharge_bound call
    simp only [traceCost,List.length_cons]
    omega

def setup {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    WordHashErasedCallSetup.Ready width × List (Call width) :=
  (WordHashMaterializedSetup.assemble limit frame destination heap scratch fuel value next,
    [⟨limit,frame,destination,heap,scratch,fuel,value,next⟩])
theorem setup_trace {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    (setup limit frame destination heap scratch fuel value next).2.length=1 := rfl
def hashed {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) :
    WordHashMaterializedBank.Ready width × List (Call width) :=
  let assembled:=setup limit frame destination heap scratch fuel value next
  (⟨assembled.1.context,WordHashErasedHashWork.prepare assembled.1.metadata reg assembled.1.machine⟩,assembled.2)
theorem hashed_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) :
    (hashed limit frame destination heap scratch fuel value next reg).1=WordHashMaterializedBank.hashed limit frame destination heap scratch fuel value next reg ∧
      (hashed limit frame destination heap scratch fuel value next reg).2.length=1 := by exact ⟨rfl,rfl⟩
def put {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) :
    (Machine width × Word width) × List (Call width) :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  (WordHashErasedKernels.put ready.1.context value ready.1.machine,ready.2)
theorem put_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) :
    (put limit frame destination heap scratch key value).1=WordHashMaterializedBank.put limit frame destination heap scratch key value ∧
      (put limit frame destination heap scratch key value).2.length=1 := by exact ⟨rfl,rfl⟩
def query {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    (Machine width × Word width) × List (Call width) :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  (WordHashErasedKernels.query ready.1.context ready.1.machine,ready.2)
theorem query_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    (query limit frame destination heap scratch key).1=WordHashMaterializedBank.query limit frame destination heap scratch key ∧
      (query limit frame destination heap scratch key).2.length=1 := by exact ⟨rfl,rfl⟩
def unlink {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) : WordHashHeapPut.State width × List (Call width) :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  (WordHashWordInsert.result (WordHashErasedKernels.unlinkChain ready.1.context ready.1.machine),ready.2)
theorem unlink_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    (unlink limit frame destination heap scratch key).1=WordHashMaterializedBank.unlink limit frame destination heap scratch key ∧
      (unlink limit frame destination heap scratch key).2.length=1 := by exact ⟨rfl,rfl⟩
def plant {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) : WordHashHeapPut.State width × List (Call width) :=
  let ready:=hashed limit frame destination heap scratch key value location .fuel
  (WordHashWordInsert.result (WordHashErasedWordProgram.run ready.1.context WordHashWordPlant.code ready.1.machine),ready.2)
theorem plant_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) :
    (plant limit frame destination heap scratch location key value).1=WordHashMaterializedBank.plant limit frame destination heap scratch location key value ∧
      (plant limit frame destination heap scratch location key value).2.length=1 := by exact ⟨rfl,rfl⟩
def close {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) : WordHashHeapPut.State width × List (Call width) :=
  let assembled:=setup limit frame destination heap scratch (live frame destination) (word width 0) (word width 0)
  (WordHashWordInsert.result (WordHashErasedWordProgram.run assembled.1.context WordHashWordPlant.closeCode assembled.1.machine),assembled.2)
theorem close_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) :
    (close limit frame destination heap scratch).1=WordHashMaterializedBank.close limit frame destination heap scratch ∧
      (close limit frame destination heap scratch).2.length=1 := by exact ⟨rfl,rfl⟩
end DynamicLexBFS.WordHashMaterializedTraceBank
