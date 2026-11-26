module
public import WordHashInteriorBank
public import WordHashMaterializedErase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashInteriorErase
open WordHashLookupPacket WordHashFlatControl
open WordHashControlFrames (live)
open WordHashFlatCaller (Store)
open WordHashInteriorStore (machine context)

def unlink {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) : WordHashHeapPut.State width :=
  WordHashInteriorBank.unlink limit (WordHashInteriorBank.refresh frame destination bank scratch) destination bank.memory scratch key

theorem unlink_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) :
    unlink limit frame destination bank scratch key=WordHashMaterializedErase.unlink limit frame destination bank scratch key := by
  simp only [unlink,WordHashInteriorBank.unlink_equal,WordHashInteriorBank.refresh_equal,WordHashMaterializedErase.unlink]

def plant {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) : WordHashHeapPut.State width :=
  WordHashInteriorBank.plant limit (WordHashInteriorBank.refresh frame destination bank scratch) destination bank.memory scratch location key value

theorem plant_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) :
    plant limit frame destination bank scratch location key value=WordHashMaterializedErase.plant limit frame destination bank scratch location key value := by
  simp only [plant,WordHashInteriorBank.plant_equal,WordHashInteriorBank.refresh_equal,WordHashMaterializedErase.plant]

def close {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) : WordHashHeapPut.State width :=
  WordHashInteriorBank.close limit (WordHashInteriorBank.refresh frame destination bank scratch) destination bank.memory scratch

theorem close_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) :
    close limit frame destination bank scratch=WordHashMaterializedErase.close limit frame destination bank scratch := by
  simp only [close,WordHashInteriorBank.close_equal,WordHashInteriorBank.refresh_equal,WordHashMaterializedErase.close]

def queried {width : Nat} (state : Store width) : Store width :=
  WordHashInteriorLookup.query (WordHashFlatCaller.write state (.argument .live) (state.registers (.packet false .value)))

theorem queried_machine {width : Nat} (state : Store width) :
    machine (queried state)=(WordHashErasedKernels.query (context state) (machine state)).1 := by
  unfold queried
  rw [(WordHashInteriorLookup.query_refinement _).1,WordHashInteriorStore.context_write_argument,WordHashInteriorStore.machine_write_argument]

theorem queried_context {width : Nat} (state : Store width) : context (queried state)=context state := by
  unfold queried
  rw [(WordHashInteriorLookup.query_refinement _).2.2,WordHashInteriorStore.context_write_argument]

def tailCode : WordHashWordProgram.Code :=
  .sequence (.assign .cursor (.metadata .live)) WordHashWordRecordLoad.loadCode

def tail {width : Nat} (state : Store width) : Store width := WordHashInteriorStore.run tailCode state

theorem tail_machine {width : Nat} (state : Store width) : machine (tail state)=
    WordHashErasedWordProgram.run (context state) WordHashWordRecordLoad.loadCode
      {(machine state) with packet:={(machine state).packet with cursor:=(context state).live}} := by
  rw [tail,WordHashInteriorStore.machine_run]
  rfl

theorem tail_context {width : Nat} (state : Store width) : context (tail state)=context state :=
  WordHashInteriorStore.context_run tailCode state

theorem tail_original_key {width : Nat} (state : Store width) :
    (tail (queried state)).registers (.argument .live)=(machine state).packet.value := by
  rw [tail,WordHashInteriorKernels.word_argument,queried,WordHashInteriorKernels.query_replacement]
  rfl

-- All words needed across destructive bank calls are finite saved fields,
-- never an old Machine or RAM snapshot. The branch is chosen before the call.
def inside {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (scratch : Packet width)
    (state : Store width) : WordHashHeapPut.State width :=
  let bank : WordHashHeapPut.State width:=⟨state.heap,(context state).initialized,(context state).live⟩
  let searched:=queried state
  if WordHashInteriorStore.test WordHashWordErase.missing searched then bank else
    let loaded:=tail searched
    if WordHashInteriorStore.test WordHashWordErase.loadMissing loaded then bank else
      let saved : WordHashInteriorUnlink.Saved width:=
        ⟨WordHashInteriorStore.evaluate (.subtract (.register .cursor) (.literal 1)) searched,
          loaded.registers (.argument .live),loaded.registers (.packet false .key),loaded.registers (.packet false .value)⟩
      let lastSlot:=WordHashInteriorStore.evaluate (.subtract (.metadata .live) (.literal 1)) loaded
      if saved.address.val=lastSlot.val then
        close limit frame destination (unlink limit frame destination bank scratch saved.next) scratch
      else
        let first:=unlink limit frame destination bank scratch saved.next
        let second:=unlink limit frame destination first scratch saved.key
        let planted:=plant limit frame destination second scratch saved.address saved.key saved.value
        close limit frame destination planted scratch

theorem inside_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) (scratch : Packet width)
    (state : Store width) : inside limit frame destination scratch state=
      WordHashMaterializedErase.inside limit frame destination scratch (context state) (machine state) := by
  simp only [inside,WordHashMaterializedErase.inside,WordHashInteriorStore.test_refinement,
    WordHashInteriorStore.evaluate_refinement,tail_original_key,WordHashInteriorUnlink.read_packet,WordHashScalarLanguage.get,
    tail_machine,tail_context,queried_machine,queried_context,unlink_equal,plant_equal,close_equal]
  repeat' first | rfl | (split <;> try simp_all only [])

def erase {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) : WordHashHeapPut.State width :=
  let ready:=WordHashInteriorBank.hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  inside limit frame destination scratch ready

theorem erase_equal {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    erase limit frame destination heap scratch key=WordHashMaterializedErase.erase limit frame destination heap scratch key := by
  have h:=WordHashInteriorBank.hashed_equal limit frame destination heap scratch (live frame destination) key (word width 0) .value
  simp only [erase,inside_equal,h.1,h.2,WordHashMaterializedErase.erase]

theorem unlink_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (key : Word width) :
    unlink limit frame destination bank scratch key=(WordHashABIErase.unlink limit frame destination bank scratch key).bank := by
  rw [unlink_equal]
  exact WordHashMaterializedErase.unlink_erasure limit frame destination bank scratch key

theorem plant_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) (location key value : Word width) :
    plant limit frame destination bank scratch location key value=(WordHashABIErase.plant limit frame destination bank scratch location key value).bank := by
  rw [plant_equal]
  exact WordHashMaterializedErase.plant_erasure limit frame destination bank scratch location key value

theorem close_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) :
    close limit frame destination bank scratch=(WordHashABIErase.close limit frame destination bank scratch).bank := by
  rw [close_equal]
  exact WordHashMaterializedErase.close_erasure limit frame destination bank scratch

theorem erase_erasure {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) :
    erase limit frame destination heap scratch key=(WordHashABIErase.erase limit frame destination heap scratch key).1.bank := by
  rw [erase_equal]
  exact WordHashMaterializedErase.erase_erasure limit frame destination heap scratch key
end DynamicLexBFS.WordHashInteriorErase
