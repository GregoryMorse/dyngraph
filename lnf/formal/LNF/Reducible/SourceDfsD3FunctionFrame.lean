module

public import LNF.Reducible.SourceDfsD3Guards

public section

/-! Completion of the literal prefix with an arbitrary mutating suffix.
    Early return excludes that suffix for EVERY complete execution. The suffix
    relation supplies no correctness/preservation property and may change any
    backend object. This bridge therefore needs no D1/D2 or after-state premise. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

inductive FunctionRun (suffix : String → State → State → Prop)
    (program : PrefixProgram) (before : State) : State → Prop where
  | returned (result : Result) (prefixRun : execute program before = some result)
      (control : result.control = .returnNone) : FunctionRun suffix program before result.state
  | continued {after : State} (result : Result) (prefixRun : execute program before = some result)
      (control : result.control = .enterSuffix)
      (body : suffix program.suffixSourceName result.state after) :
      FunctionRun suffix program before after

theorem functionRun_return_frame (suffix : String → State → State → Prop)
    (program : PrefixProgram) (before : State) (returned : Result)
    (prefixRun : execute program before = some returned)
    (control : returned.control = .returnNone) :
    (∃ after, FunctionRun suffix program before after) ∧
      ∀ after, FunctionRun suffix program before after →
        after = returned.state ∧ after.backend = before.backend := by
  constructor
  · exact ⟨returned.state, .returned returned prefixRun control⟩
  · intro after run
    cases run with
    | returned result actual actualControl =>
      have same : result = returned := Option.some.inj (actual.symm.trans prefixRun)
      cases same
      exact ⟨rfl, execute_backend program before returned prefixRun⟩
    | continued result actual actualControl body =>
      have same : result = returned := Option.some.inj (actual.symm.trans prefixRun)
      cases same
      rw [control] at actualControl
      cases actualControl

universe u
variable {V : Type u}

theorem insertion_function_preserves {J : Jungle V} (state : State)
    (memory : JungleMemory J state.backend) (x y : V)
    (arguments : Arguments memory state.environment x y)
    (nonForwardCross : ¬ J.post (some x) < J.pre (some y))
    (suffix : String → State → State → Prop) :
    (∃ after, FunctionRun suffix insertionProgram state after) ∧
      ∀ after, FunctionRun suffix insertionProgram state after →
        after.backend = state.backend ∧
        (∀ name ∈ argumentNames, after.environment name = state.environment name) := by
  have frame := functionRun_return_frame suffix insertionProgram state
    ⟨executePrelude insertionProgram.prelude state, .returnNone⟩
    (insertion_nonForwardCross_returns state memory x y arguments nonForwardCross) rfl
  refine ⟨frame.1, ?_⟩
  intro after run
  have exactState := (frame.2 after run).1
  refine ⟨(frame.2 after run).2, ?_⟩
  rw [exactState]
  exact insertionPrelude_arguments state

theorem deletion_function_preserves {J : Jungle V} (state : State)
    (memory : JungleMemory J state.backend) (x y : V)
    (arguments : Arguments memory state.environment x y)
    (nonTree : ¬ J.realTreeEdge x y)
    (suffix : String → State → State → Prop) :
    (∃ after, FunctionRun suffix deletionProgram state after) ∧
      ∀ after, FunctionRun suffix deletionProgram state after →
        after.backend = state.backend ∧
        (∀ name ∈ argumentNames, after.environment name = state.environment name) := by
  have frame := functionRun_return_frame suffix deletionProgram state
    ⟨executePrelude deletionProgram.prelude state, .returnNone⟩
    (deletion_nonTree_returns state memory x y arguments nonTree) rfl
  refine ⟨frame.1, ?_⟩
  intro after run
  have exactState := (frame.2 after run).1
  refine ⟨(frame.2 after run).2, ?_⟩
  rw [exactState]
  exact deletionPrelude_arguments state

theorem insertion_function_all_fields {J : Jungle V} (state : State)
    (memory : JungleMemory J state.backend) (x y : V)
    (arguments : Arguments memory state.environment x y)
    (nonForwardCross : ¬ J.post (some x) < J.pre (some y))
    (suffix : String → State → State → Prop) (after : State)
    (run : FunctionRun suffix insertionProgram state after) :
    (∀ address, after.backend address = state.backend address) ∧
      (∀ name ∈ treeFields,
        readAttribute after.backend (.reference memory.treeAddress) name =
          readAttribute state.backend (.reference memory.treeAddress) name) := by
  have frame := (insertion_function_preserves state memory x y arguments nonForwardCross suffix).2
    after run
  constructor
  · intro address
    exact congrArg (fun heap => heap address) frame.1
  · intro name _
    exact congrArg (fun heap => readAttribute heap (.reference memory.treeAddress) name) frame.1

theorem deletion_function_all_fields {J : Jungle V} (state : State)
    (memory : JungleMemory J state.backend) (x y : V)
    (arguments : Arguments memory state.environment x y)
    (nonTree : ¬ J.realTreeEdge x y)
    (suffix : String → State → State → Prop) (after : State)
    (run : FunctionRun suffix deletionProgram state after) :
    (∀ address, after.backend address = state.backend address) ∧
      (∀ name ∈ treeFields,
        readAttribute after.backend (.reference memory.treeAddress) name =
          readAttribute state.backend (.reference memory.treeAddress) name) := by
  have frame := (deletion_function_preserves state memory x y arguments nonTree suffix).2 after run
  constructor
  · intro address
    exact congrArg (fun heap => heap address) frame.1
  · intro name _
    exact congrArg (fun heap => readAttribute heap (.reference memory.treeAddress) name) frame.1

end LNF.Reducible.DfsD3
