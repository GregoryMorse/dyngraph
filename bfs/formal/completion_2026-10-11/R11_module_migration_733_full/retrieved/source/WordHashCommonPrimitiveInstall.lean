module
public import WordHashCommonPrimitiveCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonPrimitiveInstall
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width codeAddress controlAddress)
open WordHashCommonPrimitive (Machine Program run execute bound block)

-- The literal image is a program parameter. This loader executes and counts
-- its RAM writes; construction of the image/program itself is a separate stage.
def storeWord (layout : Layout) (address value : Word (width layout)) : Program layout :=
  block [.literal .x address,.literal .y value,.store .x .y]

theorem store_memory (layout : Layout) (address value : Word (width layout)) (state : Machine layout) :
    (run (storeWord layout address value) state).memory=WordHashCommonRAM.write state.memory address value := by
  simp [storeWord,block,run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put]

theorem store_length (layout : Layout) (address value : Word (width layout)) (state : Machine layout) :
    (execute (storeWord layout address value) state).2.length=3 := WordHashCommonPrimitive.block_length _ _

def fields (layout : Layout) (pc : Nat) (values : WordHashCommonCode.Fields layout) : Nat → Program layout
  | 0 => .skip
  | n+1 => .sequence (fields layout pc values n)
      (storeWord layout (codeAddress layout pc n) (WordHashCommonInstall.field values n))

theorem fields_memory (layout : Layout) (pc : Nat) (values : WordHashCommonCode.Fields layout)
    (n : Nat) (state : Machine layout) :
    (run (fields layout pc values n) state).memory=WordHashCommonInstall.installFields layout state.memory pc values n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fields,run,store_memory,ih,WordHashCommonInstall.installFields]

theorem fields_length (layout : Layout) (pc : Nat) (values : WordHashCommonCode.Fields layout)
    (n : Nat) (state : Machine layout) : (execute (fields layout pc values n) state).2.length=3*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fields,execute,List.length_append,store_length,ih,Nat.mul_succ]

def cell (layout : Layout) (pc : Nat) (instruction : WordHashCommonImage.Cell layout) : Program layout :=
  fields layout pc (WordHashCommonCode.encode layout instruction) 6

theorem cell_memory (layout : Layout) (pc : Nat) (instruction : WordHashCommonImage.Cell layout) (state : Machine layout) :
    (run (cell layout pc instruction) state).memory=WordHashCommonInstall.installCell layout state.memory pc instruction :=
  fields_memory layout pc _ 6 state

theorem cell_length (layout : Layout) (pc : Nat) (instruction : WordHashCommonImage.Cell layout) (state : Machine layout) :
    (execute (cell layout pc instruction) state).2.length=18 := fields_length layout pc _ 6 state

def image (layout : Layout) : Nat → List (WordHashCommonImage.Cell layout) → Program layout
  | _,[] => .skip
  | start,instruction::rest => .sequence (cell layout start instruction) (image layout (start+1) rest)

theorem image_memory (layout : Layout) (start : Nat) (instructions : List (WordHashCommonImage.Cell layout))
    (state : Machine layout) :
    (run (image layout start instructions) state).memory=WordHashCommonImage.install layout state.memory start instructions := by
  induction instructions generalizing start state with
  | nil => rfl
  | cons instruction rest ih => rw [image,run,ih,cell_memory,WordHashCommonImage.install]

theorem image_length (layout : Layout) (start : Nat) (instructions : List (WordHashCommonImage.Cell layout))
    (state : Machine layout) : (execute (image layout start instructions) state).2.length=18*instructions.length := by
  induction instructions generalizing start state with
  | nil => rfl
  | cons instruction rest ih =>
    simp only [image,execute,List.length_append,cell_length,ih,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

def controls (layout : Layout) (stop : Word layout.addressWidth) : Program layout :=
  .sequence (storeWord layout (controlAddress layout 0) (WordHashCommonRAM.control layout (word layout.addressWidth 0)))
    (.sequence (storeWord layout (controlAddress layout 1) (WordHashCommonRAM.control layout stop))
      (storeWord layout (controlAddress layout 2) (WordHashCommonRAM.control layout stop)))

theorem controls_memory (layout : Layout) (stop : Word layout.addressWidth) (state : Machine layout) :
    (run (controls layout stop) state).memory=
      WordHashCommonRAM.write (WordHashCommonRAM.write (WordHashCommonRAM.write state.memory (controlAddress layout 0)
        (WordHashCommonRAM.control layout (word layout.addressWidth 0))) (controlAddress layout 1)
        (WordHashCommonRAM.control layout stop)) (controlAddress layout 2) (WordHashCommonRAM.control layout stop) := by
  rw [controls,run,run,store_memory,store_memory,store_memory]

theorem controls_length (layout : Layout) (stop : Word layout.addressWidth) (state : Machine layout) :
    (execute (controls layout stop) state).2.length=9 := by
  simp only [controls,execute,List.length_append,store_length]

def ready (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) : Program layout :=
  let stop:=word layout.addressWidth (WordHashCodeCompile.size program)
  .sequence (image layout 0 (WordHashWideCompile.compile 0 stop program)) (controls layout stop)

theorem ready_memory (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (state : Machine layout) :
    (execute (ready layout program) state).1.memory=WordHashCommonInvoke.ready layout program state.memory := by
  rw [WordHashCommonPrimitive.execute_erasure]
  dsimp only [ready]
  rw [run,controls_memory,image_memory]
  rfl

theorem ready_length (layout : Layout) (program : WordHashCompiledBody.Program layout.dataWidth) (state : Machine layout) :
    (execute (ready layout program) state).2.length=18*WordHashCodeCompile.size program+9 := by
  simp only [ready,execute,List.length_append,image_length,controls_length,WordHashWideCompile.compile_length]

end DynamicLexBFS.WordHashCommonPrimitiveInstall
