module
public import WordHashCommonFamily

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonPrimitive
open WordHashLookupPacket (Word)
open WordHashCommonLayout (Layout width)
open WordHashCommonRAM (Memory)

inductive Register where
  | pc | tag | a | b | c | d | next | x | y | z | fuel
  deriving DecidableEq

def registers : List Register := [.pc,.tag,.a,.b,.c,.d,.next,.x,.y,.z,.fuel]

theorem registers_complete (r : Register) : r∈registers := by cases r <;> decide
theorem registers_length : registers.length=11 := rfl

abbrev Bank (layout : Layout) := Register → Word (width layout)

structure Machine (layout : Layout) where
  memory : Memory layout
  registers : Bank layout

def put {layout : Layout} (state : Machine layout) (destination : Register) (value : Word (width layout)) : Machine layout :=
  {state with registers:=fun target=>if target=destination then value else state.registers target}

inductive Operation where
  | add | subtract | multiply | bitAnd

def calculate {layout : Layout} : Operation → Word (width layout) → Word (width layout) → Word (width layout)
  | .add,left,right => WordHashCommonWord.add left right
  | .subtract,left,right => WordHashCommonWord.subtract left right
  | .multiply,left,right => WordHashCommonWord.multiply left right
  | .bitAnd,left,right => WordHashCommonCode.bitAnd left right

inductive Atom (layout : Layout) where
  | literal (destination : Register) (value : Word (width layout))
  | move (destination source : Register)
  | load (destination address : Register)
  | store (address source : Register)
  | binary (operation : Operation) (destination left right : Register)

def atom {layout : Layout} (instruction : Atom layout) (state : Machine layout) : Machine layout :=
  match instruction with
  | .literal destination value => put state destination value
  | .move destination source => put state destination (state.registers source)
  | .load destination address => put state destination (state.memory (state.registers address))
  | .store address source => {state with memory:=WordHashCommonRAM.write state.memory (state.registers address) (state.registers source)}
  | .binary operation destination left right => put state destination (calculate operation (state.registers left) (state.registers right))

inductive Comparison where
  | equal | less

def compare {layout : Layout} : Comparison → Word (width layout) → Word (width layout) → Bool
  | .equal,left,right => decide (left.val=right.val)
  | .less,left,right => decide (left.val<right.val)

inductive Program (layout : Layout) where
  | skip
  | atom (instruction : Atom layout)
  | sequence (first second : Program layout)
  | branch (comparison : Comparison) (left right : Register) (yes no : Program layout)

-- One event is one executed common-word literal/move, load/store, arithmetic/
-- bitwise operation, or comparison. No dictionary or desired-cost contract.
inductive Event where
  | literal | move | load | store | add | subtract | multiply | bitAnd | equal | less

def event {layout : Layout} : Atom layout → Event
  | .literal _ _ => .literal
  | .move _ _ => .move
  | .load _ _ => .load
  | .store _ _ => .store
  | .binary .add _ _ _ => .add
  | .binary .subtract _ _ _ => .subtract
  | .binary .multiply _ _ _ => .multiply
  | .binary .bitAnd _ _ _ => .bitAnd

def comparisonEvent : Comparison → Event
  | .equal => .equal
  | .less => .less

-- Saturating subtraction is expanded: comparison, then either zero loading
-- or subtraction in its non-underflow branch. It is not one hidden primitive.
def events {layout : Layout} (instruction : Atom layout) (state : Machine layout) : List Event :=
  match instruction with
  | .binary .subtract _ left right =>
    if (state.registers left).val<(state.registers right).val then [.less,.literal] else [.less,.subtract]
  | _ => [event instruction]

def atomBound {layout : Layout} : Atom layout → Nat
  | .binary .subtract _ _ _ => 2
  | _ => 1

theorem events_length {layout : Layout} (instruction : Atom layout) (state : Machine layout) :
    (events instruction state).length=atomBound instruction := by
  cases instruction with
  | binary operation destination left right =>
    cases operation with
    | subtract => dsimp only [events,atomBound];split <;> rfl
    | add | multiply | bitAnd => rfl
  | literal | move | load | store => rfl

def run {layout : Layout} : Program layout → Machine layout → Machine layout
  | .skip,state => state
  | .atom instruction,state => atom instruction state
  | .sequence first second,state => run second (run first state)
  | .branch comparison left right yes no,state =>
    if compare comparison (state.registers left) (state.registers right) then run yes state else run no state

def execute {layout : Layout} : Program layout → Machine layout → Machine layout × List Event
  | .skip,state => (state,[])
  | .atom instruction,state => (atom instruction state,events instruction state)
  | .sequence first second,state =>
    let before:=execute first state
    let after:=execute second before.1
    (after.1,before.2++after.2)
  | .branch comparison left right yes no,state =>
    let next:=if compare comparison (state.registers left) (state.registers right) then execute yes state else execute no state
    (next.1,comparisonEvent comparison::next.2)

theorem subtract_execution {layout : Layout} (state : Machine layout) (destination left right : Register) :
    execute (.atom (.binary .subtract destination left right)) state=
      (if (state.registers left).val<(state.registers right).val then
        (put state destination (WordHashLookupPacket.word (width layout) 0),[Event.less,Event.literal])
       else
        (put state destination (WordHashLookupPacket.word (width layout) ((state.registers left).val-(state.registers right).val)),
          [Event.less,Event.subtract])) := by
  simp only [execute,atom,events,calculate,WordHashCommonWord.subtract]
  split <;> rfl

theorem execute_erasure {layout : Layout} (program : Program layout) (state : Machine layout) :
    (execute program state).1=run program state := by
  induction program generalizing state with
  | skip | atom => rfl
  | sequence first second ihf ihs => simp only [execute,run,ihf,ihs]
  | branch comparison left right yes no ihy ihn =>
    dsimp only [execute,run]
    split <;> simp only [ihy,ihn]

def bound {layout : Layout} : Program layout → Nat
  | .skip => 0
  | .atom instruction => atomBound instruction
  | .sequence first second => bound first+bound second
  | .branch _ _ _ yes no => 1+max (bound yes) (bound no)

theorem executed_bound {layout : Layout} (program : Program layout) (state : Machine layout) :
    (execute program state).2.length≤bound program := by
  induction program generalizing state with
  | skip => exact Nat.le_refl _
  | atom instruction => exact Nat.le_of_eq (events_length instruction state)
  | sequence first second ihf ihs =>
    have hf:=ihf state
    have hs:=ihs (execute first state).1
    simp only [execute,List.length_append,bound]
    omega
  | branch comparison left right yes no ihy ihn =>
    have hy:=ihy state
    have hn:=ihn state
    have hmy:=Nat.le_max_left (bound yes) (bound no)
    have hmn:=Nat.le_max_right (bound yes) (bound no)
    dsimp only [execute,bound]
    split <;> simp only [List.length_cons] <;> omega

def block {layout : Layout} : List (Atom layout) → Program layout
  | [] => .skip
  | head::rest => .sequence (.atom head) (block rest)

def listBound {layout : Layout} : List (Atom layout) → Nat
  | [] => 0
  | head::rest => atomBound head+listBound rest

theorem block_bound {layout : Layout} (instructions : List (Atom layout)) : bound (block instructions)=listBound instructions := by
  induction instructions with
  | nil => rfl
  | cons head rest ih => simp only [block,bound,listBound,ih]

theorem block_length {layout : Layout} (instructions : List (Atom layout)) (state : Machine layout) :
    (execute (block instructions) state).2.length=listBound instructions := by
  induction instructions generalizing state with
  | nil => rfl
  | cons head rest ih => simp only [block,execute,List.length_append,events_length,ih,listBound]

def atomPreserves {layout : Layout} (r : Register) : Atom layout → Prop
  | .literal destination _ | .move destination _ | .load destination _ | .binary _ destination _ _ => r≠destination
  | .store _ _ => True

def Preserves {layout : Layout} (r : Register) : Program layout → Prop
  | .skip => True
  | .atom instruction => atomPreserves r instruction
  | .sequence first second => Preserves r first ∧ Preserves r second
  | .branch _ _ _ yes no => Preserves r yes ∧ Preserves r no

theorem run_preserves {layout : Layout} (r : Register) (program : Program layout) (state : Machine layout) (safe : Preserves r program) :
    (run program state).registers r=state.registers r := by
  induction program generalizing state with
  | skip => rfl
  | atom instruction =>
    cases instruction <;> simp_all only [Preserves,atomPreserves,run,atom,put,ite_false]
  | sequence first second ihf ihs =>
    rw [run,ihs _ safe.2,ihf _ safe.1]
  | branch comparison left right yes no ihy ihn =>
    dsimp only [run]
    split
    · exact ihy _ safe.1
    · exact ihn _ safe.2

end DynamicLexBFS.WordHashCommonPrimitive
