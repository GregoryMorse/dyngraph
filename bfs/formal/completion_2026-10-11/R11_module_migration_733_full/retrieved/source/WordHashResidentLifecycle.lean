module
public import WordHashResidentIR

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashResidentLifecycle
open WordHashLookupPacket WordHashFlatControl WordHashResidentIR
open WordHashWordProgram (Context)

def retireCode : Code := sequence
  [.branch (.equal (.field .source) (.literal 1))
     (.assign .secondReserved (.literal 0)) (.assign .firstReserved (.literal 0)),
   .assign .tag (.literal 0),.assign .source (.field .destination),
   .assign .oldCapacity (.field .newCapacity),.assign .newCapacity (.literal 0),
   .assign .head (.field .otherHead),.assign .count (.field .otherCount)]

def normalizeCode : Code :=
  .branch (.equal (.field .tag) (.literal 1))
    (.branch (.equal (.field .count) (.literal 0)) retireCode .skip) .skip

theorem normalize_output {width : Nat} (hw : 0<width) (context : Context width) (frame : Frame width) :
    (run context normalizeCode frame).1=WordHashFlatNormalize.normalize frame := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (Nat.one_lt_two_pow_iff.mpr (by omega : width≠0))
  by_cases ht : frame.tag.val=1 <;> by_cases hc : frame.count.val=0 <;> by_cases hs : frame.source.val=1 <;>
    simp [normalizeCode,retireCode,sequence,run,test,evaluate,WordHashFrameReadProgram.get,WordHashFrameReadProgram.put,
      WordHashFlatNormalize.normalize,unflag,h0,h1,ht,hc,hs]

theorem normalize_work {width : Nat} (context : Context width) (frame : Frame width) :
    (run context normalizeCode frame).2≤34 :=
  work_bound context normalizeCode frame

theorem normalize_encoded {width : Nat} (hw : 0<width) (context : Context width)
    (state : WordHashArenaMode.State width) (fixed : WordHashSeedFixed.Fixed width) :
    (run context normalizeCode (encode state fixed)).1=encode (WordHashArenaMode.normalize state) fixed := by
  rw [normalize_output hw,WordHashFlatNormalize.normalize_encode hw]

def initializeCode : Code := sequence
  [.assign .tag (.literal 0),.assign .source (.literal 0),.assign .destination (.literal 0),
   .assign .oldCapacity (.literal 4),.assign .newCapacity (.literal 0),
   .assign .firstReserved (.literal 4),.assign .secondReserved (.literal 0),
   .assign .head (.literal 0),.assign .count (.literal 0),
   .assign .otherHead (.literal 0),.assign .otherCount (.literal 0),
   .assign .firstBits (.metadata .start),.assign .firstSalt (.metadata .capacity),
   .assign .secondBits (.metadata .start),.assign .secondSalt (.metadata .capacity)]

def initialState {width : Nat} (memory : Word width → Word width) (hash : Word width → Fin 4) : WordHashArenaMode.State width :=
  ⟨⟨word width 4,word width 0,memory⟩,.single 4 hash false,word width 0,word width 0,word width 0,word width 0⟩

theorem initialize_output {width : Nat} (context : Context width) (frame : Frame width)
    (memory : Word width → Word width) (hash : Word width → Fin 4) :
    (run context initializeCode frame).1=
      encode (initialState memory hash) ⟨⟨context.start,context.capacity⟩,⟨context.start,context.capacity⟩⟩ := by rfl

theorem initialize_work {width : Nat} (context : Context width) (frame : Frame width) :
    (run context initializeCode frame).2=46 := by rfl

theorem initial_state_exact {width : Nat} (limit : Nat) (memory : Word width → Word width) (hash : Word width → Fin 4)
    (hl : 4≤limit) (hspace : 14*limit+7<2^width) :
    WordHashArenaInitialized.initial limit memory hash=some (initialState memory hash) := by
  have hg : 0<4 ∧ 4≤limit ∧ 14*limit+7<2^width:=⟨by decide,hl,hspace⟩
  simp [WordHashArenaInitialized.initial,WordHashArena.reserve,hg,WordHashArena.vacant,
    WordHashArenaInitialized.blank,word_value width 0 (Nat.two_pow_pos width),WordHashArena.assign,initialState]

theorem initialized_frame {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (raw : Word width) (frame : Frame width) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    let params:=WordHashSeedMetadata.params hw 2 (WordHashSeedMetadata.sample hw raw)
    let context : Context width:=⟨params.bits,params.salt,word width 0,word width 0⟩
    ∃ state,WordHashArenaInitialized.initial limit.val memory
      (WordHashSeededRequest.initialHash (WordHashSeedMetadata.sample hw raw))=some state ∧
      (run context initializeCode frame).1=encode state (WordHashSeedFixed.initialFixed hw (WordHashSeedMetadata.sample hw raw)) ∧
      (run context initializeCode frame).2=46 := by
  dsimp only
  refine ⟨_,initial_state_exact limit.val memory _ hl hspace,?_,initialize_work _ frame⟩
  exact initialize_output _ frame memory _

def enterCode : Code := sequence
  [.assign .tag (.literal 1),.assign .destination (.metadata .capacity),
   .assign .newCapacity (.metadata .start),.assign .firstReserved (.metadata .initialized),
   .assign .secondReserved (.metadata .live),.assign .otherHead (.literal 0),.assign .otherCount (.literal 0)]

theorem enter_work {width : Nat} (context : Context width) (frame : Frame width) :
    (run context enterCode frame).2=22 := by rfl

theorem enter_output {width : Nat} (state : WordHashArenaMode.State width) (fixed : WordHashSeedFixed.Fixed width)
    (cap : Nat) (hash : Word width → Fin cap) (slot : Bool) (hl : state.layout=.single cap hash slot)
    (request : WordHashArenaEntry.Request width) (arena : WordHashArena.State width) (newSlot : Bool) :
    (run ⟨word width request.cap,flag width newSlot,arena.first,arena.second⟩ enterCode (encode state fixed)).1=
      encode (WordHashArenaEntry.enter state cap hash slot request arena newSlot) fixed := by
  simp only [enterCode,sequence,run,evaluate,WordHashFrameReadProgram.put,WordHashWordProgram.contextGet,
    WordHashFlatControl.encode,hl,WordHashArenaEntry.enter]

theorem enter_normalized_output {width : Nat} (hw : 0<width) (state : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) (cap : Nat) (hash : Word width → Fin cap) (slot : Bool)
    (hl : state.layout=.single cap hash slot) (request : WordHashArenaEntry.Request width)
    (arena : WordHashArena.State width) (newSlot : Bool) :
    (run ⟨word width request.cap,flag width newSlot,arena.first,arena.second⟩
      (.sequence enterCode normalizeCode) (encode state fixed)).1=
      encode (WordHashArenaMode.normalize (WordHashArenaEntry.enter state cap hash slot request arena newSlot)) fixed := by
  simp only [run,enter_output state fixed cap hash slot hl request arena newSlot]
  exact normalize_encoded hw _ _ fixed

theorem enter_normalized_work {width : Nat} (context : Context width) (frame : Frame width) :
    (run context (.sequence enterCode normalizeCode) frame).2≤57 :=
  work_bound context (.sequence enterCode normalizeCode) frame

def metadataCode (lane : Bool) : Code :=
  if lane then .sequence (.assign .secondBits (.metadata .start)) (.assign .secondSalt (.metadata .capacity))
  else .sequence (.assign .firstBits (.metadata .start)) (.assign .firstSalt (.metadata .capacity))

theorem metadata_work {width : Nat} (context : Context width) (frame : Frame width) (lane : Bool) :
    (run context (metadataCode lane) frame).2=5 := by cases lane <;> rfl

theorem metadata_encoded {width : Nat} (state : WordHashArenaMode.State width) (fixed : WordHashSeedFixed.Fixed width)
    (next : WordHashSeedMetadata.Params width) (lane : Bool) :
    (run ⟨next.bits,next.salt,word width 0,word width 0⟩ (metadataCode lane) (encode state fixed)).1=
      encode state (WordHashSeedFixed.store fixed lane next) := by
  cases lane <;> cases hl : state.layout <;>
    simp [metadataCode,run,evaluate,WordHashWordProgram.contextGet,WordHashFrameReadProgram.put,
      WordHashFlatControl.encode,hl,WordHashSeedFixed.store]

def counterCode (destination : Bool) : Code :=
  if destination then .sequence (.assign .otherHead (.metadata .start)) (.assign .otherCount (.metadata .capacity))
  else .sequence (.assign .head (.metadata .start)) (.assign .count (.metadata .capacity))

theorem counter_work {width : Nat} (context : Context width) (frame : Frame width) (destination : Bool) :
    (run context (counterCode destination) frame).2=5 := by cases destination <;> rfl

theorem counter_output {width : Nat} (frame : Frame width) (bank : WordHashHeapPut.State width) (destination : Bool) :
    (run ⟨bank.headCount,bank.liveCount,word width 0,word width 0⟩ (counterCode destination) frame).1=
      WordHashFrameCounters.update frame destination bank := by cases destination <;> rfl

end DynamicLexBFS.WordHashResidentLifecycle
