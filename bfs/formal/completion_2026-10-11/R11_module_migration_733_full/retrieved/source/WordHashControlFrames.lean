module
public import WordHashFlatNormalize

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashControlFrames
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashFlatControl WordHashSeedMetadata
open WordHashScalarLanguage (get put)

def slot {width : Nat} (frame : Frame width) (destination : Bool) : Word width :=
  if destination then frame.destination else frame.source
def capacity {width : Nat} (frame : Frame width) (destination : Bool) : Word width :=
  if destination then frame.newCapacity else frame.oldCapacity
def head {width : Nat} (frame : Frame width) (destination : Bool) : Word width :=
  if destination then frame.otherHead else frame.head
def live {width : Nat} (frame : Frame width) (destination : Bool) : Word width :=
  if destination then frame.otherCount else frame.count
def metadata {width : Nat} (frame : Frame width) (destination : Bool) : Params width :=
  if unflag (slot frame destination) then ⟨frame.secondBits,frame.secondSalt⟩ else ⟨frame.firstBits,frame.firstSalt⟩

def memory {width : Nat} (frame : Frame width) (address : Word width) : Word width :=
  ((pack frame)[address.val]?).getD (word width 0)

def stageCode (destination : Bool) : Code :=
  .sequence (.assign .fuel (.metadata .start))
  (.sequence (.assign .cursor (.metadata .capacity))
  (.sequence (.assign .nodeTag (.metadata .initialized))
  (.sequence (.assign .key (.load (.literal (if destination then 4 else 3))))
  (.sequence (.assign .value (.load (.literal (if destination then 9 else 7))))
  (.sequence (.assign .next (.load (.literal (if destination then 10 else 8))))
  (.sequence (.assign .answerTag (.load (.literal (if destination then 2 else 1))))
  (.sequence
    (.branch (.equal (.register .answerTag) (.literal 1))
      (.assign .answer (.add (.literal 1) (.multiply (.literal 7) (.metadata .live))))
      (.assign .answer (.literal 1)))
    (.branch (.equal (.register .answerTag) (.literal 1))
      (.sequence (.assign .query (.load (.literal 13))) (.assign .control (.load (.literal 14))))
      (.sequence (.assign .query (.load (.literal 11))) (.assign .control (.load (.literal 12))))))))))))

def staged {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (fuel value next : Word width) : Machine width :=
  ⟨⟨(metadata frame destination).salt,fuel,value,(metadata frame destination).bits,next,
    capacity frame destination,head frame destination,live frame destination,slot frame destination,
    word width (WordHashArena.base limit.val (unflag (slot frame destination)))⟩,memory frame⟩

theorem stage_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width)
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) :
    (run ⟨fuel,value,next,limit⟩ (stageCode destination) ⟨scratch,memory frame⟩).1=
      staged limit frame destination fuel value next := by
  cases destination
  · by_cases hs : frame.source.val=1 <;>
      simp (disch:=omega) [stageCode,staged,metadata,slot,capacity,head,live,memory,pack,List.getElem?_cons_zero,
        run,test,evaluate,contextGet,WordHashScalarLanguage.put,WordHashScalarLanguage.get,word_value,unflag,WordHashArena.base,hs]
  · by_cases hs : frame.destination.val=1 <;>
      simp (disch:=omega) [stageCode,staged,metadata,slot,capacity,head,live,memory,pack,List.getElem?_cons_zero,
        run,test,evaluate,contextGet,WordHashScalarLanguage.put,WordHashScalarLanguage.get,word_value,unflag,WordHashArena.base,hs]

theorem stage_work {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (fuel value next : Word width) :
    (run ⟨fuel,value,next,limit⟩ (stageCode destination) ⟨scratch,memory frame⟩).2≤47 := by
  have hb:=work_bound (⟨fuel,value,next,limit⟩ : Context width) (stageCode destination) (⟨scratch,memory frame⟩ : Machine width)
  have he : bound (stageCode destination)=47:=by cases destination <;> rfl
  rw [he] at hb
  exact hb

def entryCode : Code :=
  .sequence (.assign .value (.register .cursor))
  (.sequence (.assign .next (.register .nodeTag))
  (.sequence (.assign .nodeTag (.metadata .initialized))
  (.sequence (.assign .control (.literal 0))
  (.sequence (.assign .cursor (.literal 0))
  (.sequence (.assign .query (.literal 0))
  (.sequence (.assign .key (.literal 0))
  (.sequence (.assign .answerTag (.literal 0)) (.assign .answer (.literal 0)))))))))

theorem entry_refinement {width : Nat} (context : Context width) (machine : Machine width) :
    (run context entryCode machine).1=WordHashWordErase.entry
      ⟨machine.memory,context.initialized,context.live⟩ (word width 0)
      machine.packet.fuel machine.packet.cursor machine.packet.nodeTag ∧
      (run context entryCode machine).2=26 := ⟨rfl,rfl⟩

def context {width : Nat} (packet : Packet width) : Context width := ⟨packet.answer,packet.key,packet.value,packet.next⟩
def params {width : Nat} (packet : Packet width) : Params width := ⟨packet.query,packet.pc⟩

structure CallFrame (width : Nat) where
  context : Context width
  metadata : Params width
  machine : Machine width
  work : Nat

def assemble {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) : CallFrame width :=
  let stage:=run ⟨fuel,value,next,limit⟩ (stageCode destination) ⟨scratch,memory frame⟩
  let context:=context stage.1.packet
  let metadata:=params stage.1.packet
  let entry:=run context entryCode stage.1
  ⟨context,metadata,{entry.1 with memory:=heap},stage.2+entry.2+2⟩

def contextSpec {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) : Context width :=
  ⟨word width (WordHashArena.base limit.val (unflag (slot frame destination))),
    capacity frame destination,head frame destination,live frame destination⟩

def bank {width : Nat} (frame : Frame width) (destination : Bool) (heap : Word width → Word width) : WordHashHeapPut.State width :=
  ⟨heap,head frame destination,live frame destination⟩

theorem assemble_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width)
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) :
    (assemble limit frame destination heap scratch fuel value next).context=contextSpec limit frame destination ∧
      (assemble limit frame destination heap scratch fuel value next).metadata=metadata frame destination ∧
      (assemble limit frame destination heap scratch fuel value next).machine=
        WordHashWordErase.entry (bank frame destination heap) (word width 0) fuel value next ∧
      (assemble limit frame destination heap scratch fuel value next).work≤75 := by
  have hs:=stage_refinement limit frame destination scratch fuel value next hwidth hbase
  have hw:=stage_work limit frame destination scratch fuel value next
  have he:=entry_refinement (contextSpec limit frame destination) (staged limit frame destination fuel value next)
  unfold assemble
  dsimp only
  rw [hs]
  dsimp only [context,params,staged,contextSpec] at he ⊢
  rw [he.1,he.2]
  refine ⟨rfl,rfl,rfl,?_⟩
  omega

end DynamicLexBFS.WordHashControlFrames
