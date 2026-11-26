module

import LNF.Jungle

@[expose] public section

/-! Sequential source semantics for the finite, read-only DFS prefixes.
    Fresh local sets/closures live in the callee's private allocation region.
    Existing backend addresses may alias without any separation premise.
    Dictionary/list operations are the paper's ordinary integer-key operations;
    arbitrary Python subclasses, callbacks and physical runtime refinement are
    outside this source semantics. A false guard stops at the mutating suffix,
    and does not assert anything about that suffix's execution. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

inductive Value where
  | none
  | integer (value : Int)
  | boolean (value : Bool)
  | reference (address : Nat)
  | local (address : Nat)
  deriving DecidableEq

inductive Object where
  | dictionary (entries : Int → Option Value) (iterationOrder : List Int)
  | array (entries : List Value)
  | attributes (entries : String → Option Value) (iterationOrder : List String)
  | set (iterationOrder : List Value)
  | opaque (tag : Nat)

abbrev Heap := Nat → Option Object
abbrev Environment := String → Option Value

inductive LocalObject where
  | emptySet
  | function (sourceName : String)

structure State where
  backend : Heap
  environment : Environment
  privateObjects : List LocalObject

inductive Expression where
  | variable (name : String)
  | integer (value : Int)
  | attribute (receiver : Expression) (name : String)
  | subscript (receiver key : Expression)

def readAttribute (heap : Heap) (receiver : Value) (name : String) : Option Value :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.attributes entries _) => entries name
    | _ => none
  | _ => none

def readSubscript (heap : Heap) (receiver key : Value) : Option Value :=
  match receiver, key with
  | .reference address, .integer index =>
    match heap address with
    | some (.dictionary entries _) => entries index
    | some (.array entries) =>
      if 0 ≤ index then entries[index.toNat]? else none
    | _ => none
  | _, _ => none

def evaluate (heap : Heap) (env : Environment) : Expression → Option Value
  | .variable name => env name
  | .integer value => some (.integer value)
  | .attribute receiver name => do
    let value ← evaluate heap env receiver
    readAttribute heap value name
  | .subscript receiver key => do
    let value ← evaluate heap env receiver
    let index ← evaluate heap env key
    readSubscript heap value index

inductive Comparison where
  | greater
  | unequal
  | less

structure Guard where
  comparison : Comparison
  left : Expression
  right : Expression

def compareValues (comparison : Comparison) (left right : Value) : Option Bool :=
  match comparison with
  | .unequal => some (decide (left ≠ right))
  | .greater =>
    match left, right with
    | .integer a, .integer b => some (decide (b < a))
    | _, _ => none
  | .less =>
    match left, right with
    | .integer a, .integer b => some (decide (a < b))
    | _, _ => none

def evaluateGuard (heap : Heap) (env : Environment) (guard : Guard) : Option Bool := do
  let left ← evaluate heap env guard.left
  let right ← evaluate heap env guard.right
  compareValues guard.comparison left right

inductive LocalStatement where
  | emptySet (name : String)
  | defineFunction (name : String)

def bindPrivate (state : State) (name : String) (object : LocalObject) : State :=
  { backend := state.backend
    environment := fun identifier =>
      if identifier = name then some (.local state.privateObjects.length)
      else state.environment identifier
    privateObjects := state.privateObjects ++ [object] }

def executeLocal (state : State) : LocalStatement → State
  | .emptySet name => bindPrivate state name .emptySet
  | .defineFunction name => bindPrivate state name (.function name)

def executePrelude : List LocalStatement → State → State
  | [], state => state
  | statement :: rest, state => executePrelude rest (executeLocal state statement)

structure PrefixProgram where
  prelude : List LocalStatement
  returnGuard : Guard
  suffixSourceName : String

inductive Control where
  | returnNone
  | enterSuffix
  deriving DecidableEq

structure Result where
  state : State
  control : Control

def execute (program : PrefixProgram) (state : State) : Option Result := do
  let entered := executePrelude program.prelude state
  let guard ← evaluateGuard entered.backend entered.environment program.returnGuard
  pure ⟨entered, if guard then .returnNone else .enterSuffix⟩

theorem executeLocal_backend (state : State) (statement : LocalStatement) :
    (executeLocal state statement).backend = state.backend := by
  cases statement <;> rfl

theorem executePrelude_backend (prelude : List LocalStatement) (state : State) :
    (executePrelude prelude state).backend = state.backend := by
  induction prelude generalizing state with
  | nil => rfl
  | cons statement rest ih =>
    exact (ih _).trans (executeLocal_backend _ _)

theorem execute_backend (program : PrefixProgram) (state : State) (result : Result)
    (run : execute program state = some result) : result.state.backend = state.backend := by
  unfold execute at run
  cases read : evaluateGuard (executePrelude program.prelude state).backend
      (executePrelude program.prelude state).environment program.returnGuard with
  | none => simp [read] at run
  | some answer =>
    simp only [read, Option.bind_some, pure, Option.some.injEq] at run
    cases run
    exact executePrelude_backend _ _

theorem execute_observation {A : Type} (program : PrefixProgram) (state : State)
    (result : Result) (run : execute program state = some result) (observe : Heap → A) :
    observe result.state.backend = observe state.backend :=
  congrArg observe (execute_backend program state result run)

theorem execute_return (program : PrefixProgram) (state : State)
    (guard : evaluateGuard (executePrelude program.prelude state).backend
      (executePrelude program.prelude state).environment program.returnGuard = some true) :
    execute program state = some ⟨executePrelude program.prelude state, .returnNone⟩ := by
  simp [execute, guard]

def statementName : LocalStatement → String
  | .emptySet name => name
  | .defineFunction name => name

theorem executeLocal_environment (state : State) (statement : LocalStatement)
    (name : String) (separate : name ≠ statementName statement) :
    (executeLocal state statement).environment name = state.environment name := by
  cases statement <;> simp_all [executeLocal, bindPrivate, statementName]

theorem executePrelude_environment (prelude : List LocalStatement) (state : State)
    (name : String) (separate : ∀ statement ∈ prelude, name ≠ statementName statement) :
    (executePrelude prelude state).environment name = state.environment name := by
  induction prelude generalizing state with
  | nil => rfl
  | cons statement rest ih =>
    have head := separate statement (by simp)
    have tail : ∀ item ∈ rest, name ≠ statementName item := by
      intro item member
      exact separate item (by simp [member])
    exact (ih _ tail).trans (executeLocal_environment _ _ _ head)

end LNF.Reducible.DfsD3
