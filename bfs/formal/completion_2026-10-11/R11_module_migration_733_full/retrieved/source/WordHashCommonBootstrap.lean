module
public import WordHashCommonPrimitive

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBootstrap
open WordHashLookupPacket (word)
open WordHashCommonLayout (Layout width controlAddress)
open WordHashCommonPrimitive (Register Machine Program Atom Operation Comparison block run execute bound)

def fetch (layout : Layout) (destination : Register) (field : Nat) : Program layout := block
  [.literal .x (word (width layout) 6),.binary .multiply .x .x .pc,
   .literal .y (word (width layout) field),.binary .add .x .x .y,
   .literal .y (word (width layout) (WordHashCommonLayout.codeBase layout)),.binary .add .x .y .x,
   .load destination .x]

def header (layout : Layout) : Program layout :=
  .sequence (block [.literal .x (controlAddress layout 0),.load .pc .x])
  (.sequence (fetch layout .tag 0) (.sequence (fetch layout .a 1) (.sequence (fetch layout .b 2)
  (.sequence (fetch layout .c 3) (.sequence (fetch layout .d 4) (fetch layout .next 5))))))

structure Header (layout : Layout) (before after : Machine layout) : Prop where
  memory : after.memory=before.memory
  pc : after.registers .pc=before.memory (controlAddress layout 0)
  tag : after.registers .tag=before.memory (WordHashCommonCode.fetchAddress layout (before.memory (controlAddress layout 0)) 0)
  a : after.registers .a=before.memory (WordHashCommonCode.fetchAddress layout (before.memory (controlAddress layout 0)) 1)
  b : after.registers .b=before.memory (WordHashCommonCode.fetchAddress layout (before.memory (controlAddress layout 0)) 2)
  c : after.registers .c=before.memory (WordHashCommonCode.fetchAddress layout (before.memory (controlAddress layout 0)) 3)
  d : after.registers .d=before.memory (WordHashCommonCode.fetchAddress layout (before.memory (controlAddress layout 0)) 4)
  next : after.registers .next=before.memory (WordHashCommonCode.fetchAddress layout (before.memory (controlAddress layout 0)) 5)

theorem header_correct (layout : Layout) (state : Machine layout) : Header layout state (run (header layout) state) := by
  constructor <;> simp [header,fetch,block,run,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,
    WordHashCommonPrimitive.calculate,WordHashCommonCode.fetchAddress]

def finish (layout : Layout) : Program layout := block [.literal .x (controlAddress layout 0),.store .x .next]

def binaryBody (layout : Layout) (operation : Operation) : Program layout :=
  .sequence (block [.load .x .b,.load .y .c,.binary operation .x .x .y,.binary .bitAnd .x .x .d,.store .a .x]) (finish layout)

def branchBody (layout : Layout) (comparison : Comparison) : Program layout :=
  .sequence (block [.load .x .a,.load .y .b])
    (.branch comparison .x .y
      (block [.literal .x (controlAddress layout 0),.store .x .c])
      (block [.literal .x (controlAddress layout 0),.store .x .d]))

def body (layout : Layout) : Nat → Program layout
  | 1 => .sequence (.atom (.store .a .b)) (finish layout)
  | 2 => .sequence (block [.load .x .b,.store .a .x]) (finish layout)
  | 3 => binaryBody layout .add
  | 4 => binaryBody layout .subtract
  | 5 => binaryBody layout .multiply
  | 6 => .sequence (block [.load .x .b,.load .x .x,.store .a .x]) (finish layout)
  | 7 => .sequence (block [.load .x .b,.store .a .x]) (finish layout)
  | 8 => .sequence (block [.load .x .a,.load .y .b,.store .x .y]) (finish layout)
  | 9 => finish layout
  | 10 => branchBody layout .equal
  | 11 => branchBody layout .less
  | _ => .skip

-- Eleven actual literal-load/comparison pairs perform numeric dispatch.
def dispatch (layout : Layout) : List Nat → Program layout
  | [] => .skip
  | tag::rest => .sequence (.atom (.literal .z (word (width layout) tag)))
      (.branch .equal .tag .z (body layout tag) (dispatch layout rest))

def program (layout : Layout) : Program layout :=
  .sequence (header layout) (dispatch layout [1,2,3,4,5,6,7,8,9,10,11])

theorem header_bound (layout : Layout) : bound (header layout)=44 := by
  simp only [header,fetch,bound,WordHashCommonPrimitive.block_bound,WordHashCommonPrimitive.listBound,WordHashCommonPrimitive.atomBound]

theorem program_bound (layout : Layout) : bound (program layout)=71 := by
  simp only [program,header_bound,dispatch,body,binaryBody,branchBody,finish,bound,
    WordHashCommonPrimitive.block_bound,WordHashCommonPrimitive.listBound,WordHashCommonPrimitive.atomBound]
  rfl

theorem memory_ite {layout : Layout} (condition : Prop) [Decidable condition] (yes no : Machine layout) :
    (if condition then yes else no).memory=(if condition then yes.memory else no.memory) := by
  split <;> rfl

theorem write_ite {layout : Layout} (condition : Prop) [Decidable condition]
    (memory : WordHashCommonRAM.Memory layout) (address yes no : WordHashLookupPacket.Word (width layout)) :
    WordHashCommonRAM.write memory address (if condition then yes else no)=
      (if condition then WordHashCommonRAM.write memory address yes else WordHashCommonRAM.write memory address no) := by
  split <;> rfl

theorem program_correct (layout : Layout) (state : Machine layout) :
    (run (program layout) state).memory=WordHashCommonCode.step layout state.memory := by
  have hh:=header_correct layout state
  change (run (dispatch layout [1,2,3,4,5,6,7,8,9,10,11]) (run (header layout) state)).memory=_
  generalize he : run (header layout) state=fetched at *
  simp [dispatch,body,binaryBody,branchBody,finish,block,run,memory_ite,write_ite,WordHashCommonPrimitive.atom,WordHashCommonPrimitive.put,
    WordHashCommonPrimitive.calculate,WordHashCommonPrimitive.compare,hh.memory,hh.tag,hh.a,hh.b,hh.c,hh.d,hh.next,
    WordHashCommonCode.step,WordHashCommonCode.small_value]

theorem executed_correct_bound (layout : Layout) (state : Machine layout) :
    (execute (program layout) state).1.memory=WordHashCommonCode.step layout state.memory ∧
      (execute (program layout) state).2.length≤71 := by
  constructor
  · rw [WordHashCommonPrimitive.execute_erasure]
    exact program_correct layout state
  · exact Nat.le_trans (WordHashCommonPrimitive.executed_bound (program layout) state) (Nat.le_of_eq (program_bound layout))

theorem program_preserves_fuel (layout : Layout) : WordHashCommonPrimitive.Preserves .fuel (program layout) := by
  simp [program,header,fetch,dispatch,body,binaryBody,branchBody,finish,block,
    WordHashCommonPrimitive.Preserves,WordHashCommonPrimitive.atomPreserves]

end DynamicLexBFS.WordHashCommonBootstrap
