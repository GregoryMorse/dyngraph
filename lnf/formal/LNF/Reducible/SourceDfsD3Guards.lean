module

public import LNF.Reducible.SourceDfsD3Program
public import LNF.Jungle

public section

/-! The exact source guards are derived from ordinary current jungle reads.
    Nothing in these inputs constrains a desired after-state. The complete
    existing heap, rather than a selected set of abstract fields, is framed. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

universe u
variable {V : Type u}

structure JungleMemory (J : Jungle V) (heap : Heap) where
  label : Option V → Int
  label_injective : Function.Injective label
  virtual_label : label none = 0
  treeAddress : Nat
  parentAddress : Nat
  intervalAddress : Nat
  intervalCell : Option V → Nat
  attributes : String → Option Value
  attributeOrder : List String
  parents : Int → Option Value
  parentOrder : List Int
  intervals : Int → Option Value
  intervalOrder : List Int
  tree_heap : heap treeAddress = some (.attributes attributes attributeOrder)
  tree_root : attributes "virtual_root" = some (.integer (label none))
  tree_parent : attributes "pred" = some (.reference parentAddress)
  parent_heap : heap parentAddress = some (.dictionary parents parentOrder)
  parent_read : ∀ v, parents (label (some v)) = some (.integer (label (J.parent v)))
  interval_heap : heap intervalAddress = some (.dictionary intervals intervalOrder)
  interval_read : ∀ v, intervals (label v) = some (.reference (intervalCell v))
  cell_heap : ∀ v, heap (intervalCell v) =
    some (.array [.integer (J.pre v), .integer (J.post v)])

structure Arguments {J : Jungle V} {heap : Heap} (memory : JungleMemory J heap)
    (env : Environment) (x y : V) : Prop where
  tree : env "dfs_tree" = some (.reference memory.treeAddress)
  intervals : env "dfs_int" = some (.reference memory.intervalAddress)
  source : env "x" = some (.integer (memory.label (some x)))
  target : env "y" = some (.integer (memory.label (some y)))

@[expose] def argumentNames : List String :=
  ["succ", "pred", "dfs_tree", "dfs_int", "dfs_revint", "x", "y"]

theorem insertionPrelude_arguments (state : State) (name : String)
    (argument : name ∈ argumentNames) :
    (executePrelude insertionProgram.prelude state).environment name =
      state.environment name := by
  apply executePrelude_environment
  intro statement member
  simp only [insertionProgram, List.mem_cons, List.not_mem_nil, or_false] at member
  have excluded : statementName statement ∉ argumentNames := by
    rcases member with rfl | rfl | rfl <;> decide
  intro same
  exact excluded (same ▸ argument)

theorem deletionPrelude_arguments (state : State) (name : String)
    (argument : name ∈ argumentNames) :
    (executePrelude deletionProgram.prelude state).environment name =
      state.environment name := by
  apply executePrelude_environment
  intro statement member
  simp only [deletionProgram, List.mem_cons, List.not_mem_nil, or_false] at member
  have excluded : statementName statement ∉ argumentNames := by
    rcases member with rfl | rfl | rfl | rfl <;> decide
  intro same
  exact excluded (same ▸ argument)

theorem insertionPrelude_binding {J : Jungle V} (state : State)
    (memory : JungleMemory J state.backend) (x y : V)
    (arguments : Arguments memory state.environment x y) :
    Arguments memory (executePrelude insertionProgram.prelude state).environment x y := by
  constructor
  · exact (insertionPrelude_arguments _ _ (by simp [argumentNames])).trans arguments.tree
  · exact (insertionPrelude_arguments _ _ (by simp [argumentNames])).trans arguments.intervals
  · exact (insertionPrelude_arguments _ _ (by simp [argumentNames])).trans arguments.source
  · exact (insertionPrelude_arguments _ _ (by simp [argumentNames])).trans arguments.target

theorem deletionPrelude_binding {J : Jungle V} (state : State)
    (memory : JungleMemory J state.backend) (x y : V)
    (arguments : Arguments memory state.environment x y) :
    Arguments memory (executePrelude deletionProgram.prelude state).environment x y := by
  constructor
  · exact (deletionPrelude_arguments _ _ (by simp [argumentNames])).trans arguments.tree
  · exact (deletionPrelude_arguments _ _ (by simp [argumentNames])).trans arguments.intervals
  · exact (deletionPrelude_arguments _ _ (by simp [argumentNames])).trans arguments.source
  · exact (deletionPrelude_arguments _ _ (by simp [argumentNames])).trans arguments.target

theorem insertionGuard_read {J : Jungle V} {heap : Heap} (memory : JungleMemory J heap)
    (env : Environment) (x y : V) (arguments : Arguments memory env x y) :
    evaluateGuard heap env insertionProgram.returnGuard =
      some (decide (J.pre (some y) < J.post (some x))) := by
  simp [evaluateGuard, insertionProgram, evaluate, arguments.intervals,
    arguments.source, arguments.target, readSubscript, memory.interval_heap,
    memory.interval_read, memory.cell_heap, compareValues]

theorem forwardCrossGuard_read {J : Jungle V} {heap : Heap} (memory : JungleMemory J heap)
    (env : Environment) (x y : V) (arguments : Arguments memory env x y) :
    evaluateGuard heap env forwardCrossGuard =
      some (decide (J.post (some x) < J.pre (some y))) := by
  simp [evaluateGuard, forwardCrossGuard, evaluate, arguments.intervals,
    arguments.source, arguments.target, readSubscript, memory.interval_heap,
    memory.interval_read, memory.cell_heap, compareValues]

theorem deletionGuard_read {J : Jungle V} {heap : Heap} (memory : JungleMemory J heap)
    (env : Environment) (x y : V) (arguments : Arguments memory env x y) :
    evaluateGuard heap env deletionProgram.returnGuard =
      some (decide (memory.label (J.parent y) ≠ memory.label (some x))) := by
  simp [evaluateGuard, deletionProgram, evaluate, arguments.tree,
    arguments.source, arguments.target, readAttribute, memory.tree_heap,
    memory.tree_parent, readSubscript, memory.parent_heap, memory.parent_read,
    compareValues, Value.integer.injEq]

theorem insertionGuard_of_nonForwardCross (J : Jungle V) (x y : V)
    (nonForwardCross : ¬ J.post (some x) < J.pre (some y)) :
    J.pre (some y) < J.post (some x) := by
  have distinct := J.events_distinct (some y) (some x)
  omega

theorem insertion_nonForwardCross_returns {J : Jungle V} (state : State)
    (memory : JungleMemory J state.backend) (x y : V)
    (arguments : Arguments memory state.environment x y)
    (nonForwardCross : ¬ J.post (some x) < J.pre (some y)) :
    execute insertionProgram state =
      some ⟨executePrelude insertionProgram.prelude state, .returnNone⟩ := by
  apply execute_return
  rw [executePrelude_backend]
  rw [insertionGuard_read memory _ x y (insertionPrelude_binding state memory x y arguments)]
  simp [insertionGuard_of_nonForwardCross J x y nonForwardCross]

theorem deletion_nonTree_returns {J : Jungle V} (state : State)
    (memory : JungleMemory J state.backend) (x y : V)
    (arguments : Arguments memory state.environment x y)
    (nonTree : ¬ J.realTreeEdge x y) :
    execute deletionProgram state =
      some ⟨executePrelude deletionProgram.prelude state, .returnNone⟩ := by
  apply execute_return
  rw [executePrelude_backend]
  rw [deletionGuard_read memory _ x y (deletionPrelude_binding state memory x y arguments)]
  have separate : memory.label (J.parent y) ≠ memory.label (some x) := by
    intro same
    exact nonTree (memory.label_injective same)
  simp [separate]

theorem insertion_nonForwardCross_preserves {J : Jungle V} (state : State)
    (memory : JungleMemory J state.backend) (x y : V)
    (arguments : Arguments memory state.environment x y)
    (nonForwardCross : ¬ J.post (some x) < J.pre (some y)) :
    ∃ result, execute insertionProgram state = some result ∧
      result.control = .returnNone ∧ result.state.backend = state.backend ∧
      (∀ name ∈ argumentNames, result.state.environment name = state.environment name) := by
  refine ⟨⟨executePrelude insertionProgram.prelude state, .returnNone⟩,
    insertion_nonForwardCross_returns state memory x y arguments nonForwardCross,
    rfl, executePrelude_backend _ _, ?_⟩
  exact insertionPrelude_arguments state

theorem deletion_nonTree_preserves {J : Jungle V} (state : State)
    (memory : JungleMemory J state.backend) (x y : V)
    (arguments : Arguments memory state.environment x y)
    (nonTree : ¬ J.realTreeEdge x y) :
    ∃ result, execute deletionProgram state = some result ∧
      result.control = .returnNone ∧ result.state.backend = state.backend ∧
      (∀ name ∈ argumentNames, result.state.environment name = state.environment name) := by
  refine ⟨⟨executePrelude deletionProgram.prelude state, .returnNone⟩,
    deletion_nonTree_returns state memory x y arguments nonTree,
    rfl, executePrelude_backend _ _, ?_⟩
  exact deletionPrelude_arguments state

theorem insertion_self_returns {J : Jungle V} (state : State)
    (memory : JungleMemory J state.backend) (x : V)
    (arguments : Arguments memory state.environment x x) :
    execute insertionProgram state =
      some ⟨executePrelude insertionProgram.prelude state, .returnNone⟩ := by
  apply insertion_nonForwardCross_returns state memory x x arguments
  have interval := J.interval_valid (some x)
  omega

theorem timestamp_guard_boundary (J : Jungle V) (x y : V) :
    J.post (some x) ≠ J.pre (some y) ∧
      (¬ J.post (some x) < J.pre (some y) ↔ J.pre (some y) < J.post (some x)) := by
  have distinct := J.events_distinct (some y) (some x)
  omega

theorem execute_all_tree_attributes (program : PrefixProgram) (state : State)
    (result : Result) (run : execute program state = some result) (tree : Value) :
    ∀ name ∈ treeFields,
      readAttribute result.state.backend tree name = readAttribute state.backend tree name := by
  intro name _
  exact execute_observation program state result run (fun heap => readAttribute heap tree name)

theorem execute_all_objects (program : PrefixProgram) (state : State)
    (result : Result) (run : execute program state = some result) :
    ∀ address, result.state.backend address = state.backend address := by
  intro address
  exact execute_observation program state result run (fun heap => heap address)

end LNF.Reducible.DfsD3
