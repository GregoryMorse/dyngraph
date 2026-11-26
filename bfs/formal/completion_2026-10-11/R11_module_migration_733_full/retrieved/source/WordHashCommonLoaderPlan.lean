module
public import WordHashCommonRawReady

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonLoaderPlan
open WordHashLookupPacket (word)
open WordHashCommonLayout (Layout width)
open WordHashCommonMetadataMachine (State)
open WordHashCommonFieldGenerator (Value)

inductive Target where
  | x | y | z
  deriving DecidableEq

def register : Target → WordHashCommonPrimitive.Register
  | .x => .x | .y => .y | .z => .z

inductive Op where
  | literal (destination : Target) (value : Nat)
  | base (destination : Target)
  | mask (destination : Target)
  | add (destination : Target)
  | bitAnd (destination : Target)
  | store

def step {layout : Layout} (op : Op) (state : State layout) : State layout :=
  match op with
  | .literal destination value => {state with core:=WordHashCommonPrimitive.put state.core (register destination) (word (width layout) value)}
  | .base destination => {state with core:=WordHashCommonPrimitive.put state.core (register destination) state.base}
  | .mask destination => {state with core:=WordHashCommonPrimitive.put state.core (register destination) state.mask}
  | .add destination => {state with core:=(WordHashCommonPrimitive.put state.core (register destination)
      (WordHashCommonWord.add (state.core.registers (register destination)) (state.core.registers .z)))}
  | .bitAnd destination => {state with core:=(WordHashCommonPrimitive.put state.core (register destination)
      (WordHashCommonCode.bitAnd (state.core.registers (register destination)) (state.core.registers .z)))}
  | .store => {state with core:={state.core with memory:=WordHashCommonRAM.write state.core.memory (state.core.registers .x) (state.core.registers .y)}}

def event : Op → WordHashCommonPrimitive.Event
  | .literal _ _ => .literal
  | .base _ | .mask _ => .move
  | .add _ => .add
  | .bitAnd _ => .bitAnd
  | .store => .store

-- This executor interprets the stored plan directly. It does not specialize
-- a loader AST or invoke the raw compiler during execution.
def execute {layout : Layout} : List Op → State layout → State layout × List WordHashCommonPrimitive.Event
  | [],state => (state,[])
  | op::rest,state =>
    let next:=execute rest (step op state)
    (next.1,event op::next.2)

theorem execute_events {layout : Layout} (plan : List Op) (state : State layout) :
    (execute plan state).2=plan.map event := by
  induction plan generalizing state with
  | nil => rfl
  | cons op rest ih => simp only [execute,List.map_cons,ih]

theorem execute_length {layout : Layout} (plan : List Op) (state : State layout) :
    (execute plan state).2.length=plan.length := by rw [execute_events,List.length_map]

theorem execute_append {layout : Layout} (first second : List Op) (state : State layout) :
    execute (first++second) state=
      let before:=execute first state
      let after:=execute second before.1
      (after.1,before.2++after.2) := by
  induction first generalizing state with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append,execute,ih,List.cons_append]

def offset (destination : Target) (value : Nat) : List Op := [.base destination,.literal .z value,.add destination]

def value (length slots : Nat) (destination : Target) : Value → List Op
  | .scalar n => [.literal destination n]
  | .data n => [.literal destination n,.mask .z,.bitAnd destination]
  | .offset n => offset destination n
  | .mask => [.mask destination]
  | .register location => offset destination (6*length+WordHashCommonLayout.locationIndex location)
  | .scratch index => offset destination (6*length+79+index%(slots+1))

theorem value_length (length slots : Nat) (destination : Target) (descriptor : Value) :
    (value length slots destination descriptor).length≤3 := by cases descriptor <;> simp [value,offset]

theorem value_execute (layout : Layout) (destination : Target) (descriptor : Value) (state : State layout) :
    execute (value layout.length layout.slots destination descriptor) state=
      WordHashCommonMetadataMachine.execute (WordHashCommonFieldGenerator.generate layout (register destination) descriptor) state := by
  cases descriptor <;> simp only [value,offset,execute,step,event,register,WordHashCommonFieldGenerator.generate,
    WordHashCommonFieldGenerator.offset,WordHashCommonMetadataMachine.execute,WordHashCommonMetadataMachine.run,
    WordHashCommonPrimitive.block,WordHashCommonPrimitive.execute,WordHashCommonPrimitive.events,WordHashCommonPrimitive.event,
    WordHashCommonPrimitive.atom,WordHashCommonPrimitive.calculate,WordHashExpressionRegisters.slot,
    List.cons_append,List.nil_append]

def emit (length slots pc field : Nat) (descriptor : Value) : List Op :=
  value length slots .y descriptor++(value length slots .x (.offset (6*pc+field))++[.store])

theorem emit_length (length slots pc field : Nat) (descriptor : Value) :
    (emit length slots pc field descriptor).length≤7 := by
  have hy:=value_length length slots .y descriptor
  have hx:=value_length length slots .x (.offset (6*pc+field))
  simp only [emit,List.length_append,List.length_cons,List.length_nil]
  omega

theorem emit_execute (layout : Layout) (pc field : Nat) (descriptor : Value) (state : State layout) :
    execute (emit layout.length layout.slots pc field descriptor) state=
      WordHashCommonMetadataMachine.execute (WordHashCommonGeneratedInstall.emit layout pc field descriptor) state := by
  simp only [emit,execute_append,value_execute,register,WordHashCommonGeneratedInstall.emit,
    WordHashCommonMetadataMachine.execute,execute,step,event,WordHashCommonPrimitive.execute,
    WordHashCommonPrimitive.events,WordHashCommonPrimitive.event,WordHashCommonPrimitive.atom]

def fields (length slots pc : Nat) (descriptors : WordHashCommonGeneratedInstall.Fields) : Nat → List Op
  | 0 => []
  | n+1 => fields length slots pc descriptors n++emit length slots pc n (WordHashCommonGeneratedInstall.select descriptors n)

theorem fields_length (length slots pc : Nat) (descriptors : WordHashCommonGeneratedInstall.Fields) (n : Nat) :
    (fields length slots pc descriptors n).length≤7*n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have he:=emit_length length slots pc n (WordHashCommonGeneratedInstall.select descriptors n)
    simp only [fields,List.length_append]
    omega

theorem fields_execute (layout : Layout) (pc : Nat) (descriptors : WordHashCommonGeneratedInstall.Fields)
    (n : Nat) (state : State layout) :
    execute (fields layout.length layout.slots pc descriptors n) state=
      WordHashCommonMetadataMachine.execute (WordHashCommonGeneratedInstall.fields layout pc descriptors n) state := by
  induction n generalizing state with
  | zero => rfl
  | succ n ih => simp only [fields,execute_append,ih,emit_execute,WordHashCommonGeneratedInstall.fields,WordHashCommonMetadataMachine.execute]

def image (length slots : Nat) : Nat → List WordHashCommonRawCompile.Cell → List Op
  | _,[] => []
  | pc,entry::rest => fields length slots pc (WordHashCommonRawFields.describe entry) 6++image length slots (pc+1) rest

theorem image_length (length slots pc : Nat) (entries : List WordHashCommonRawCompile.Cell) :
    (image length slots pc entries).length≤42*entries.length := by
  induction entries generalizing pc with
  | nil => exact Nat.le_refl 0
  | cons entry rest ih =>
    have hf:=fields_length length slots pc (WordHashCommonRawFields.describe entry) 6
    have ht:=ih (pc+1)
    simp only [image,List.length_append,List.length_cons]
    omega

theorem image_execute (layout : Layout) (pc : Nat) (entries : List WordHashCommonRawCompile.Cell) (state : State layout) :
    execute (image layout.length layout.slots pc entries) state=
      WordHashCommonMetadataMachine.execute (WordHashCommonRawFields.image layout pc entries) state := by
  induction entries generalizing pc state with
  | nil => rfl
  | cons entry rest ih =>
    simp only [image,execute_append,fields_execute,ih,WordHashCommonRawFields.image,
      WordHashCommonRawFields.installCell,WordHashCommonMetadataMachine.execute]

def controls (length slots stop : Nat) : List Op :=
  emit length slots length (79+slots+1+0) (.scalar 0)++
    (emit length slots length (79+slots+1+1) (.scalar stop)++emit length slots length (79+slots+1+2) (.scalar stop))

theorem controls_length (length slots stop : Nat) : (controls length slots stop).length≤21 := by
  have h0:=emit_length length slots length (79+slots+1+0) (.scalar 0)
  have h1:=emit_length length slots length (79+slots+1+1) (.scalar stop)
  have h2:=emit_length length slots length (79+slots+1+2) (.scalar stop)
  simp only [controls,List.length_append]
  omega

theorem controls_execute (layout : Layout) (stop : Nat) (state : State layout) (fits : stop<2^layout.addressWidth) :
    execute (controls layout.length layout.slots stop) state=
      WordHashCommonMetadataMachine.execute (WordHashCommonGeneratedCall.controls layout (word layout.addressWidth stop)) state := by
  have hs:=WordHashLookupPacket.word_value layout.addressWidth stop fits
  have hz:=WordHashLookupPacket.word_value layout.addressWidth 0 (Nat.two_pow_pos layout.addressWidth)
  simp only [controls,execute_append,emit_execute,WordHashCommonGeneratedCall.controls,
    WordHashCommonGeneratedCall.control,WordHashCommonMetadataMachine.execute,hs,hz]

def ready (length slots : Nat) (program : WordHashCommonSourceTemplate.Program) : List Op :=
  image length slots 0 (WordHashCommonRawCompile.compile 0 (WordHashCommonRawCompile.size program) program)++
    controls length slots (WordHashCommonRawCompile.size program)

theorem ready_length (length slots : Nat) (program : WordHashCommonSourceTemplate.Program) :
    (ready length slots program).length≤42*WordHashCommonRawCompile.size program+21 := by
  have hi:=image_length length slots 0 (WordHashCommonRawCompile.compile 0 (WordHashCommonRawCompile.size program) program)
  rw [WordHashCommonRawCompile.compile_length] at hi
  have hc:=controls_length length slots (WordHashCommonRawCompile.size program)
  simp only [ready,List.length_append]
  omega

theorem ready_execute (layout : Layout) (program : WordHashCommonSourceTemplate.Program) (state : State layout)
    (fits : WordHashCommonRawCompile.size program<2^layout.addressWidth) :
    execute (ready layout.length layout.slots program) state=
      WordHashCommonMetadataMachine.execute (WordHashCommonRawReady.ready layout program) state := by
  simp only [ready,execute_append,image_execute,controls_execute layout _ _ fits,
    WordHashCommonRawReady.ready,WordHashCommonRawReady.image,WordHashCommonMetadataMachine.execute]

end DynamicLexBFS.WordHashCommonLoaderPlan
