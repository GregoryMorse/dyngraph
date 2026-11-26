module
public import WordHashPackedArray

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashScalarLanguage
open WordHashLookupPacket

inductive Reg where
  | control | fuel | cursor | query | nodeTag | key | value | next | answerTag | answer

def get {width : Nat} (state : Packet width) : Reg → Word width
  | .control => state.pc
  | .fuel => state.fuel
  | .cursor => state.cursor
  | .query => state.query
  | .nodeTag => state.nodeTag
  | .key => state.key
  | .value => state.value
  | .next => state.next
  | .answerTag => state.answerTag
  | .answer => state.answer

def put {width : Nat} (state : Packet width) (register : Reg) (value : Word width) : Packet width :=
  match register with
  | .control => {state with pc:=value}
  | .fuel => {state with fuel:=value}
  | .cursor => {state with cursor:=value}
  | .query => {state with query:=value}
  | .nodeTag => {state with nodeTag:=value}
  | .key => {state with key:=value}
  | .value => {state with value:=value}
  | .next => {state with next:=value}
  | .answerTag => {state with answerTag:=value}
  | .answer => {state with answer:=value}

structure Input (width : Nat) where
  data : Array (Word width)
  count : Word width

inductive Expr where
  | immediate (value : Nat)
  | register (register : Reg)
  | count
  | add (left right : Expr)
  | subtract (left right : Expr)
  | multiply (left right : Expr)
  | load (address : Expr)

def eval {width : Nat} (input : Input width) (state : Packet width) : Expr → Word width
  | .immediate value => word width value
  | .register register => get state register
  | .count => input.count
  | .add left right => word width ((eval input state left).val+(eval input state right).val)
  | .subtract left right => word width ((eval input state left).val-(eval input state right).val)
  | .multiply left right => word width ((eval input state left).val*(eval input state right).val)
  | .load address => (input.data[(eval input state address).val]?).getD (word width 0)

def expressionCost : Expr → Nat
  | .immediate _ | .register _ | .count => 2
  | .add left right | .subtract left right | .multiply left right => expressionCost left+expressionCost right+2
  | .load address => expressionCost address+3

inductive Test where
  | equal (left right : Expr)
  | less (left right : Expr)

def test {width : Nat} (input : Input width) (state : Packet width) : Test → Bool
  | .equal left right => decide ((eval input state left).val=(eval input state right).val)
  | .less left right => decide ((eval input state left).val<(eval input state right).val)

def testCost : Test → Nat
  | .equal left right | .less left right => expressionCost left+expressionCost right+3

inductive Code where
  | skip
  | assign (register : Reg) (value : Expr)
  | sequence (first second : Code)
  | branch (condition : Test) (yes no : Code)

def exec {width : Nat} (input : Input width) : Code → Packet width → Packet width
  | .skip,state => state
  | .assign register value,state => put state register (eval input state value)
  | .sequence first second,state => exec input second (exec input first state)
  | .branch condition yes no,state => if test input state condition then exec input yes state else exec input no state

def cost {width : Nat} (input : Input width) : Code → Packet width → Nat
  | .skip,_ => 1
  | .assign _ value,_ => expressionCost value+2
  | .sequence first second,state => cost input first state+cost input second (exec input first state)+1
  | .branch condition yes no,state => testCost condition+if test input state condition then cost input yes state else cost input no state

def bound : Code → Nat
  | .skip => 1
  | .assign _ value => expressionCost value+2
  | .sequence first second => bound first+bound second+1
  | .branch condition yes no => testCost condition+max (bound yes) (bound no)

theorem cost_bound (width : Nat) (input : Input width) (code : Code) (state : Packet width) :
    cost input code state≤bound code := by
  induction code generalizing state with
  | skip | assign => exact Nat.le_refl _
  | sequence first second ihf ihs =>
    exact Nat.add_le_add_right (Nat.add_le_add (ihf state) (ihs (exec input first state))) 1
  | branch condition yes no ihy ihn =>
    simp only [cost,bound]
    split
    · exact Nat.add_le_add_left (Nat.le_trans (ihy state) (Nat.le_max_left _ _)) _
    · exact Nat.add_le_add_left (Nat.le_trans (ihn state) (Nat.le_max_right _ _)) _

end DynamicLexBFS.WordHashScalarLanguage
