module
public import WordHashCommonFieldGenerator

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonGeneratedInstall
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width codeAddress)
open WordHashCommonPrimitive (Register)
open WordHashCommonMetadataMachine (State Program run execute)
open WordHashCommonFieldGenerator (Value meaning generate)

theorem generator_frame (layout : Layout) (destination other : Register) (value : Value)
    (state : State layout) (different : other≠destination) (temporary : other≠.z) :
    (run (generate layout destination value) state).core.registers other=state.core.registers other := by
  cases value <;>
    simp [generate,WordHashCommonFieldGenerator.offset,run,WordHashCommonPrimitive.run,
      WordHashCommonPrimitive.block,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,different,temporary]

def emit (layout : Layout) (pc field : Nat) (value : Value) : Program layout :=
  .sequence (generate layout .y value)
    (.sequence (generate layout .x (.offset (6*pc+field))) (.core (.atom (.store .x .y))))

theorem address_meaning (layout : Layout) (pc field : Nat) :
    meaning layout (.offset (6*pc+field))=codeAddress layout pc field := by
  simp only [meaning,codeAddress,WordHashCommonLayout.codeBase,WordHashCommonLayout.heapEnd,Nat.add_assoc]

theorem emit_correct (layout : Layout) (pc field : Nat) (value : Value) (state : State layout)
    (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    (run (emit layout pc field value) state).core.memory=
      WordHashCommonRAM.write state.core.memory (codeAddress layout pc field) (meaning layout value) ∧
    (run (emit layout pc field value) state).base=state.base ∧
    (run (emit layout pc field value) state).mask=state.mask := by
  let first:=run (generate layout .y value) state
  have hy:=WordHashCommonFieldGenerator.generated layout .y value state (by decide) base mask
  have hx:=WordHashCommonFieldGenerator.generated layout .x (.offset (6*pc+field)) first (by decide)
    (hy.2.2.1.trans base) (hy.2.2.2.trans mask)
  have hp:=generator_frame layout .x .y (.offset (6*pc+field)) first (by decide) (by decide)
  dsimp only [emit,run,WordHashCommonPrimitive.run,WordHashCommonPrimitive.atom]
  rw [hx.1,hx.2.1,address_meaning,hp,hy.1,hy.2.1]
  exact ⟨rfl,hx.2.2.1.trans hy.2.2.1,hx.2.2.2.trans hy.2.2.2⟩

theorem emit_cost (layout : Layout) (pc field : Nat) (value : Value) (state : State layout) :
    (execute (emit layout pc field value) state).2.length≤7 := by
  have hv:=WordHashCommonFieldGenerator.generation_cost layout .y value state
  have ha:=WordHashCommonFieldGenerator.generation_cost layout .x (.offset (6*pc+field))
    (execute (generate layout .y value) state).1
  simp only [emit,execute,List.length_append,WordHashCommonPrimitive.execute,
    WordHashCommonPrimitive.events,List.length_cons,List.length_nil]
  omega

def initialized_emit (layout : Layout) (pc field : Nat) (value : Value) (state : State layout) : State layout × Nat :=
  let first:=WordHashCommonMetadataMachine.start layout state
  let last:=execute (emit layout pc field value) first.1
  (last.1,first.2+last.2.length)

theorem initialized_emit_correct_cost (layout : Layout) (pc field : Nat) (value : Value) (state : State layout) :
    (initialized_emit layout pc field value state).1.core.memory=
      WordHashCommonRAM.write state.core.memory (codeAddress layout pc field) (meaning layout value) ∧
    (initialized_emit layout pc field value state).2≤6*layout.dataWidth+15 := by
  have hi:=WordHashCommonMetadataMachine.initialized layout state
  have he:=emit_correct layout pc field value (WordHashCommonMetadataMachine.start layout state).1 hi.2.1 hi.2.2.1
  have hc:=emit_cost layout pc field value (WordHashCommonMetadataMachine.start layout state).1
  dsimp only [initialized_emit]
  simp only [WordHashCommonMetadataMachine.execute_erasure]
  exact ⟨by rw [he.1,hi.1],by rw [hi.2.2.2];omega⟩

structure Fields where
  tag : Value
  a : Value
  b : Value
  c : Value
  d : Value
  next : Value

def fieldsMeaning (layout : Layout) (values : Fields) : WordHashCommonCode.Fields layout :=
  ⟨meaning layout values.tag,meaning layout values.a,meaning layout values.b,
    meaning layout values.c,meaning layout values.d,meaning layout values.next⟩

def select (values : Fields) : Nat → Value
  | 0 => values.tag
  | 1 => values.a
  | 2 => values.b
  | 3 => values.c
  | 4 => values.d
  | _ => values.next

theorem selected_meaning (layout : Layout) (values : Fields) (index : Nat) :
    meaning layout (select values index)=WordHashCommonInstall.field (fieldsMeaning layout values) index := by
  cases index with
  | zero => rfl
  | succ index => cases index with
    | zero => rfl
    | succ index => cases index with
      | zero => rfl
      | succ index => cases index with
        | zero => rfl
        | succ index => cases index with
          | zero => rfl
          | succ index => rfl

def fields (layout : Layout) (pc : Nat) (values : Fields) : Nat → Program layout
  | 0 => .core .skip
  | n+1 => .sequence (fields layout pc values n) (emit layout pc n (select values n))

theorem fields_correct (layout : Layout) (pc : Nat) (values : Fields) (n : Nat) (state : State layout)
    (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    (run (fields layout pc values n) state).core.memory=
      WordHashCommonInstall.installFields layout state.core.memory pc (fieldsMeaning layout values) n ∧
    (run (fields layout pc values n) state).base=state.base ∧
    (run (fields layout pc values n) state).mask=state.mask := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    have he:=emit_correct layout pc n (select values n) (run (fields layout pc values n) state)
      (ih.2.1.trans base) (ih.2.2.trans mask)
    dsimp only [fields,run]
    exact ⟨by rw [he.1,ih.1,selected_meaning];rfl,he.2.1.trans ih.2.1,he.2.2.trans ih.2.2⟩

theorem fields_cost (layout : Layout) (pc : Nat) (values : Fields) (n : Nat) (state : State layout) :
    (execute (fields layout pc values n) state).2.length≤7*n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have he:=emit_cost layout pc n (select values n) (execute (fields layout pc values n) state).1
    simp only [fields,execute,List.length_append]
    omega

def pack (tag : Nat) (a b c d next : Value) : Fields := ⟨.scalar tag,a,b,c,d,next⟩

def describe (layout : Layout) : WordHashCommonImage.Cell layout → Fields
  | .halt => pack 0 (.scalar 0) (.scalar 0) (.scalar 0) (.scalar 0) (.scalar 0)
  | .expression instruction next => match instruction with
    | .literal destination value => pack 1 (.scratch destination) (.data value.val) (.scalar 0) (.scalar 0) (.scalar next.val)
    | .register destination location => pack 2 (.scratch destination) (.register location) (.scalar 0) (.scalar 0) (.scalar next.val)
    | .binary operation destination left right =>
      pack (match operation with | .add => 3 | .subtract => 4 | .multiply => 5)
        (.scratch destination) (.scratch left) (.scratch right) .mask (.scalar next.val)
    | .load destination address => pack 6 (.scratch destination) (.scratch address) (.scalar 0) (.scalar 0) (.scalar next.val)
  | .assign location next => pack 7 (.register location) (.scratch 0) (.scalar 0) (.scalar 0) (.scalar next.val)
  | .store next => pack 8 (.scratch 0) (.scratch 1) (.scalar 0) (.scalar 0) (.scalar next.val)
  | .jump next => pack 9 (.scalar 0) (.scalar 0) (.scalar 0) (.scalar 0) (.scalar next.val)
  | .branch comparison yes no =>
    pack (match comparison with | .equal => 10 | .less => 11)
      (.scratch 0) (.scratch 1) (.scalar yes.val) (.scalar no.val) (.scalar 0)

theorem word_fin (bits : Nat) (value : Word bits) : word bits value.val=value :=
  Fin.ext (WordHashLookupPacket.word_value _ _ value.isLt)

theorem describe_correct (layout : Layout) (instruction : WordHashCommonImage.Cell layout) :
    fieldsMeaning layout (describe layout instruction)=WordHashCommonCode.encode layout instruction := by
  cases instruction with
  | halt => rfl
  | expression instruction next =>
    cases instruction with
    | literal destination value =>
      simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,word_fin,
        WordHashCommonRAM.control,WordHashCommonWord.embed_word]
    | register destination location =>
      simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,
        WordHashCommonRAM.control,WordHashCommonWord.embed_word]
    | load destination address =>
      simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,
        WordHashCommonRAM.control,WordHashCommonWord.embed_word]
    | binary operation destination left right =>
      cases operation <;> simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,
        WordHashCommonRAM.control,WordHashCommonWord.embed_word]
  | assign location next =>
    simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,
      WordHashCommonRAM.control,WordHashCommonWord.embed_word]
  | store next =>
    simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,
      WordHashCommonRAM.control,WordHashCommonWord.embed_word]
  | jump next =>
    simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,
      WordHashCommonRAM.control,WordHashCommonWord.embed_word]
  | branch comparison yes no =>
    cases comparison <;> simp only [describe,pack,fieldsMeaning,meaning,WordHashCommonCode.encode,WordHashCommonCode.pack,
      WordHashCommonRAM.control,WordHashCommonWord.embed_word]

def cell (layout : Layout) (pc : Nat) (instruction : WordHashCommonImage.Cell layout) : Program layout :=
  fields layout pc (describe layout instruction) 6

theorem cell_correct (layout : Layout) (pc : Nat) (instruction : WordHashCommonImage.Cell layout) (state : State layout)
    (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    (run (cell layout pc instruction) state).core.memory=
      WordHashCommonInstall.installCell layout state.core.memory pc instruction ∧
    (run (cell layout pc instruction) state).base=state.base ∧
    (run (cell layout pc instruction) state).mask=state.mask := by
  have h:=fields_correct layout pc (describe layout instruction) 6 state base mask
  rw [describe_correct] at h
  exact h

theorem cell_cost (layout : Layout) (pc : Nat) (instruction : WordHashCommonImage.Cell layout) (state : State layout) :
    (execute (cell layout pc instruction) state).2.length≤42 := fields_cost layout pc _ 6 state

def image (layout : Layout) : Nat → List (WordHashCommonImage.Cell layout) → Program layout
  | _,[] => .core .skip
  | pc,instruction::rest => .sequence (cell layout pc instruction) (image layout (pc+1) rest)

theorem image_correct (layout : Layout) (pc : Nat) (instructions : List (WordHashCommonImage.Cell layout))
    (state : State layout) (base : state.base=word (width layout) (2^layout.dataWidth))
    (mask : state.mask=word (width layout) (2^layout.dataWidth-1)) :
    (run (image layout pc instructions) state).core.memory=WordHashCommonImage.install layout state.core.memory pc instructions ∧
    (run (image layout pc instructions) state).base=state.base ∧
    (run (image layout pc instructions) state).mask=state.mask := by
  induction instructions generalizing pc state with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons instruction rest ih =>
    have hc:=cell_correct layout pc instruction state base mask
    have hr:=ih (pc+1) (run (cell layout pc instruction) state) (hc.2.1.trans base) (hc.2.2.trans mask)
    dsimp only [image,run]
    exact ⟨by rw [hr.1,hc.1];rfl,hr.2.1.trans hc.2.1,hr.2.2.trans hc.2.2⟩

theorem image_cost (layout : Layout) (pc : Nat) (instructions : List (WordHashCommonImage.Cell layout))
    (state : State layout) : (execute (image layout pc instructions) state).2.length≤42*instructions.length := by
  induction instructions generalizing pc state with
  | nil => exact Nat.le_refl 0
  | cons instruction rest ih =>
    have hc:=cell_cost layout pc instruction state
    have hr:=ih (pc+1) (execute (cell layout pc instruction) state).1
    simp only [image,execute,List.length_append,List.length_cons]
    omega

end DynamicLexBFS.WordHashCommonGeneratedInstall
