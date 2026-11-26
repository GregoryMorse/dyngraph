import WordHashCallerBank
set_option autoImplicit false
namespace DynamicLexBFS.WordHashPortBank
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
  (WordHashCallerIR.charged WordHashCallerIR.argumentCode
    (WordHashCallerSetup.initial call.limit call.frame call.destination call.heap call.scratch call.fuel call.value call.next)).2+1
theorem surcharge_eq {width : Nat} (call : Call width) : surcharge call=14 := by rfl
def traceCost {width : Nat} : List (Call width) → Nat
  | [] => 0
  | call::rest => surcharge call+traceCost rest
theorem trace_cost_eq {width : Nat} (trace : List (Call width)) : traceCost trace=14*trace.length := by
  induction trace with
  | nil => rfl
  | cons call rest ih => simp only [traceCost,surcharge_eq,List.length_cons,ih];omega
def setup {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    WordHashErasedCallSetup.Ready width × List (Call width) :=
  (WordHashCallerSetup.assemble limit frame destination heap scratch fuel value next,
    [⟨limit,frame,destination,heap,scratch,fuel,value,next⟩])
theorem setup_trace {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) :
    (setup limit frame destination heap scratch fuel value next).2.length=1 := rfl
def hashed {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) :
    WordHashCallerBank.Ready width × List (Call width) :=
  let assembled:=setup limit frame destination heap scratch fuel value next
  (⟨assembled.1.context,WordHashErasedHashWork.prepare assembled.1.metadata reg assembled.1.machine⟩,assembled.2)
theorem hashed_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) (reg : WordHashScalarLanguage.Reg) :
    (hashed limit frame destination heap scratch fuel value next reg).1=WordHashCallerBank.hashed limit frame destination heap scratch fuel value next reg ∧
      (hashed limit frame destination heap scratch fuel value next reg).2.length=1 := by exact ⟨rfl,rfl⟩
def put {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) :
    (Machine width × Word width) × List (Call width) :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  (WordHashErasedKernels.put ready.1.context value ready.1.machine,ready.2)
theorem put_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) :
    (put limit frame destination heap scratch key value).1=WordHashCallerBank.put limit frame destination heap scratch key value ∧
      (put limit frame destination heap scratch key value).2.length=1 := by exact ⟨rfl,rfl⟩
def query {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    (Machine width × Word width) × List (Call width) :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  (WordHashErasedKernels.query ready.1.context ready.1.machine,ready.2)
theorem query_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    (query limit frame destination heap scratch key).1=WordHashCallerBank.query limit frame destination heap scratch key ∧
      (query limit frame destination heap scratch key).2.length=1 := by exact ⟨rfl,rfl⟩
def unlink {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) : WordHashHeapPut.State width × List (Call width) :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  (WordHashWordInsert.result (WordHashErasedKernels.unlinkChain ready.1.context ready.1.machine),ready.2)
theorem unlink_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    (unlink limit frame destination heap scratch key).1=WordHashCallerBank.unlink limit frame destination heap scratch key ∧
      (unlink limit frame destination heap scratch key).2.length=1 := by exact ⟨rfl,rfl⟩
def plant {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) : WordHashHeapPut.State width × List (Call width) :=
  let ready:=hashed limit frame destination heap scratch key value location .fuel
  (WordHashWordInsert.result (WordHashErasedWordProgram.run ready.1.context WordHashWordPlant.code ready.1.machine),ready.2)
theorem plant_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) :
    (plant limit frame destination heap scratch location key value).1=WordHashCallerBank.plant limit frame destination heap scratch location key value ∧
      (plant limit frame destination heap scratch location key value).2.length=1 := by exact ⟨rfl,rfl⟩
def close {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) : WordHashHeapPut.State width × List (Call width) :=
  let assembled:=setup limit frame destination heap scratch (live frame destination) (word width 0) (word width 0)
  (WordHashWordInsert.result (WordHashErasedWordProgram.run assembled.1.context WordHashWordPlant.closeCode assembled.1.machine),assembled.2)
theorem close_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) :
    (close limit frame destination heap scratch).1=WordHashCallerBank.close limit frame destination heap scratch ∧
      (close limit frame destination heap scratch).2.length=1 := by exact ⟨rfl,rfl⟩
end DynamicLexBFS.WordHashPortBank
