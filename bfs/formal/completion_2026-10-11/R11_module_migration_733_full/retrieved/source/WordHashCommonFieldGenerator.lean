module
public import WordHashCommonMetadataMachine

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonFieldGenerator
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width)
open WordHashCommonPrimitive (Register)
open WordHashCommonMetadataMachine (State Program run execute)

inductive Value where
  | scalar (value : Nat)
  | data (value : Nat)
  | offset (value : Nat)
  | mask
  | register (location : WordHashCallerIR.Location)
  | scratch (index : Nat)

def meaning (layout : Layout) : Value → Word (width layout)
  | .scalar value => word (width layout) value
  | .data value => WordHashCommonRAM.data layout (word layout.dataWidth value)
  | .offset value => word (width layout) (2^layout.dataWidth+value)
  | .mask => word (width layout) (2^layout.dataWidth-1)
  | .register location => WordHashCommonLayout.registerAddress layout location
  | .scratch index => WordHashCommonRAM.scratch layout index

def offset (layout : Layout) (destination : Register) (value : Nat) : Program layout :=
  .sequence (.readBase destination) (.core (WordHashCommonPrimitive.block
    [.literal .z (word (width layout) value),.binary .add destination destination .z]))

def generate (layout : Layout) (destination : Register) : Value → Program layout
  | .scalar value => .core (.atom (.literal destination (word (width layout) value)))
  | .data value => .sequence (.core (.atom (.literal destination (word (width layout) value))))
      (.sequence (.readMask .z) (.core (.atom (.binary .bitAnd destination destination .z))))
  | .offset value => offset layout destination value
  | .mask => .readMask destination
  | .register location => offset layout destination (6*layout.length+WordHashCommonLayout.locationIndex location)
  | .scratch index => offset layout destination (6*layout.length+79+(WordHashExpressionRegisters.slot layout.slots index).val)

theorem add_words (layout : Layout) (left right : Nat) :
    WordHashCommonWord.add (word (width layout) left) (word (width layout) right)=word (width layout) (left+right) := by
  apply Fin.ext
  simp only [WordHashCommonWord.add,word,Nat.add_mod,Nat.mod_mod]

theorem offset_register (layout : Layout) (location : WordHashCallerIR.Location) :
    meaning layout (.offset (6*layout.length+WordHashCommonLayout.locationIndex location))=meaning layout (.register location) := by
  simp only [meaning,WordHashCommonLayout.registerAddress,WordHashCommonLayout.registerBase,WordHashCommonLayout.codeBase,
    WordHashCommonLayout.heapEnd,Nat.add_assoc]

theorem offset_scratch (layout : Layout) (index : Nat) :
    meaning layout (.offset (6*layout.length+79+(WordHashExpressionRegisters.slot layout.slots index).val))=meaning layout (.scratch index) := by
  simp only [meaning,WordHashCommonRAM.scratch,WordHashCommonLayout.scratchAddress,WordHashCommonLayout.scratchBase,
    WordHashCommonLayout.registerBase,WordHashCommonLayout.codeBase,WordHashCommonLayout.heapEnd,Nat.add_assoc]

theorem generated (layout : Layout) (destination : Register) (value : Value) (state : State layout)
    (different : destination≠.z) (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    (run (generate layout destination value) state).core.memory=state.core.memory ∧
    (run (generate layout destination value) state).core.registers destination=meaning layout value ∧
    (run (generate layout destination value) state).base=state.base ∧
    (run (generate layout destination value) state).mask=state.mask := by
  cases value with
  | scalar value => simp [generate,meaning,run,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put]
  | mask => simp [generate,meaning,run,WordHashCommonPrimitive.put,mask]
  | data value =>
    have hm:=WordHashCommonWord.mask_word (WordHashCommonLayout.data_width layout) value
    have he : WordHashCommonCode.bitAnd (word (width layout) value) (word (width layout) (2^layout.dataWidth-1))=
        WordHashCommonRAM.data layout (word layout.dataWidth value) := by
      rw [WordHashCommonCode.bitAnd_mask]
      exact hm
    simp [generate,meaning,run,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,
      WordHashCommonPrimitive.calculate,different,mask,he]
  | offset value =>
    simp [generate,offset,meaning,run,WordHashCommonPrimitive.block,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,
      WordHashCommonPrimitive.put,WordHashCommonPrimitive.calculate,different,base,add_words]
  | register location =>
    rw [←offset_register]
    simp [generate,offset,meaning,run,WordHashCommonPrimitive.block,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,
      WordHashCommonPrimitive.put,WordHashCommonPrimitive.calculate,different,base,add_words]
  | scratch index =>
    rw [←offset_scratch]
    simp [generate,offset,meaning,run,WordHashCommonPrimitive.block,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom,
      WordHashCommonPrimitive.put,WordHashCommonPrimitive.calculate,different,base,add_words]

theorem generation_cost (layout : Layout) (destination : Register) (value : Value) (state : State layout) :
    (execute (generate layout destination value) state).2.length≤3 := by
  cases value <;>
    simp [generate,offset,execute,WordHashCommonPrimitive.execute,WordHashCommonPrimitive.block,
      WordHashCommonPrimitive.events,WordHashCommonPrimitive.event]

def initialized_generation (layout : Layout) (destination : Register) (value : Value) (state : State layout) : State layout × Nat :=
  let first:=WordHashCommonMetadataMachine.start layout state
  let last:=execute (generate layout destination value) first.1
  (last.1,first.2+last.2.length)

theorem initialized_generation_correct_cost (layout : Layout) (destination : Register) (value : Value) (state : State layout)
    (different : destination≠.z) :
    (initialized_generation layout destination value state).1.core.memory=state.core.memory ∧
    (initialized_generation layout destination value state).1.core.registers destination=meaning layout value ∧
    (initialized_generation layout destination value state).2≤6*layout.dataWidth+11 := by
  have hi:=WordHashCommonMetadataMachine.initialized layout state
  have hg:=generated layout destination value (WordHashCommonMetadataMachine.start layout state).1 different hi.2.1 hi.2.2.1
  have hc:=generation_cost layout destination value (WordHashCommonMetadataMachine.start layout state).1
  dsimp only [initialized_generation]
  simp only [WordHashCommonMetadataMachine.execute_erasure]
  exact ⟨hg.1.trans hi.1,hg.2.1,by rw [hi.2.2.2];omega⟩

end DynamicLexBFS.WordHashCommonFieldGenerator
