module

public import LNF.Reducible.SourceCallerRegisteredSeedGraph
import LNF.Reducible.SourceCallerConstructorAttributes
import LNF.Reducible.SourceCallerConstructorDictionaryTypes
import LNF.Reducible.SourceCallerDefaultFieldHistory
import LNF.Reducible.SourceCallerEndpointDictionaryTypes
import LNF.Reducible.SourceCallerRegistrationKeyCoverage
import LNF.Reducible.SourceCallerTreeAttributeFrames

public section

/-! Native keys and semantic row addresses are outputs of actual registration.
    Empty registered input is only the graph seed, not a DFS Jungle theorem. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

private theorem registry_key_iff {state : OwnedHeap} {dictionary : Nat} {key : Int}
    (registry : GraphCellRegistry state dictionary) :
    sourceGraphKeyContains state.heap dictionary key = some true ↔
      ∃ cell, readSubscript state.heap (.reference dictionary) (.integer key) = some (.reference cell) :=
  ⟨graphCellRegistry_keyReference registry,fun ⟨_,read⟩ => sourceGraphKeyContains_reference registry.typed read⟩

theorem sourceCallerInsertionRegisterRun_graphKeys {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {node key : Int}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (run : SourceCallerInsertionRegisterRun layout node before after) :
    sourceGraphKeyContains after.heap layout.successors key = some true ↔
      key = node ∨ sourceGraphKeyContains before.heap layout.successors key = some true := by
  have current := sourceCallerInsertionRegisterRun_memory memory run
  by_cases same : key = node
  · obtain ⟨successor,predecessor,succRead,_,_,_,_,_⟩ :=
      sourceCallerInsertionRegisterRun_freshSets memory different run
    subst key
    exact ⟨fun _ => Or.inl rfl,fun _ => sourceGraphKeyContains_reference current.storage.successors.typed succRead⟩
  · rw [registry_key_iff current.storage.successors,registry_key_iff memory.storage.successors]
    have query := (sourceCallerInsertionRegisterRun_otherKeys memory different same run).1
    simp only [query,same,false_or]

theorem sourceCallerInsertionRegisterLoop_graphKeys {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (run : SourceCallerInsertionRegisterLoop layout nodes before after) :
    ∀ key, sourceGraphKeyContains after.heap layout.successors key = some true ↔
      key ∈ nodes ∨ sourceGraphKeyContains before.heap layout.successors key = some true := by
  induction run with
  | done => intro key; simp
  | @present node rest before after guard tail ih =>
    intro key
    rw [ih memory]
    simp only [List.mem_cons]
    constructor
    · intro h; rcases h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · intro h; rcases h with (h | h) | h
      · subst key; exact Or.inr guard
      · exact Or.inl h
      · exact Or.inr h
  | fresh guard head tail ih =>
    intro key
    rw [ih (sourceCallerInsertionRegisterRun_memory memory head),
      sourceCallerInsertionRegisterRun_graphKeys memory different head]
    simp only [List.mem_cons]
    constructor
    · intro h; rcases h with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · intro h; rcases h with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem sourceRedSeqStateRegistration_graphKeys {origin initialized after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized after) :
    ∀ key, sourceGraphKeyContains after.heap layout.successors key = some true ↔
      key ∈ nodes ∨ key = 1 := by
  have initial := sourceRedSeqStateRun_memory live init
  intro key
  rw [sourceCallerInsertionRegisterLoop_graphKeys (sourceRedSeqStateMemory_current initial)
    (Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2) registration]
  by_cases same : key = 1
  · simp [sourceGraphKeyContains,initial.successors.dictionaryTyped,sourceCallerRootGraphEntries,same]
  · simp [sourceGraphKeyContains,initial.successors.dictionaryTyped,sourceCallerRootGraphEntries,same]

theorem sourceRedSeqStateRegistration_graphInputReads {V : Type u}
    {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized after)
    (label : Option V → Int) (injective : Function.Injective label)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1) :
    ∃ graph : GraphSourceLayout (Option V), graph.label = label ∧ graph.dictionary = layout.successors ∧
      GraphInputReads after.heap graph none (fun _ => []) := by
  classical
  have initial := sourceRedSeqStateRun_memory live init
  have current := sourceCallerInsertionRegisterLoop_memory (sourceRedSeqStateMemory_current initial) registration
  have keys := sourceRedSeqStateRegistration_graphKeys live init registration
  have references : ∀ node : V, ∃ cell,
      readSubscript after.heap (.reference layout.successors) (.integer (label (some node))) = some (.reference cell) := by
    intro node
    exact graphCellRegistry_keyReference current.storage.successors ((keys _).mpr (covered node))
  let graph : GraphSourceLayout (Option V) := ⟨label,injective,layout.successors,
    fun node => match node with | none => 0 | some real => (references real).choose⟩
  refine ⟨graph,rfl,rfl,current.storage.successors.typed,?_,?_,?_⟩
  · intro node nonRoot
    cases node with
    | none => exact False.elim (nonRoot rfl)
    | some real => exact (references real).choose_spec
  · intro node nonRoot
    cases node with
    | none => exact False.elim (nonRoot rfl)
    | some real =>
      exact sourceRedSeqStateRegistration_emptyGraph live init registration layout.successors (Or.inl rfl)
        (label (some real)) ((references real).choose) ((references real).choose_spec)
  · intro node nonRoot child member; cases member

theorem sourceRedSeqStateRegistration_fixedVertex_firstFiveReads {V : Type u}
    {origin initialized registered after : OwnedHeap} {layout : SourceRedSeqStateLayout} {nodes : List Int}
    {calls : SourceRedSeqCompleteCallsHistory layout registered after}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label) (virtualLabel : label none = 0)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (legal : SourceFixedVertexCompleteCallsDomain layout calls) :
    ∃ graph : GraphSourceLayout (Option V), ∃ childCell intervalCell : Option V → Nat,
      graph.label = label ∧ graph.dictionary = layout.successors ∧
      GraphInputReads registered.heap graph none (fun _ => []) ∧
      readAttribute after.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) ∧
      readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference layout.dfs.parents) ∧
      (∃ entries order, after.heap layout.dfs.parents = some (.dictionary entries order)) ∧
      (∀ node, readSubscript after.heap (.reference layout.dfs.successors) (.integer (label node)) = some (.reference (childCell node))) ∧
      (∀ node, readSubscript after.heap (.reference layout.intervals) (.integer (label node)) = some (.reference (intervalCell node))) := by
  have initial := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have current := sourceCallerInsertionRegisterLoop_memory initial registration
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have domain := sourceCallerInsertionRegisterLoop_graphDomain initial different
    (sourceRedSeqStateRun_graphDomain live init) registration
  have coverage := sourceRedSeqStateRegistration_keyCoverage live different init registration
  obtain ⟨graph,labelSame,address,reads⟩ := sourceRedSeqStateRegistration_graphInputReads live init registration label injective covered
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live init
  have frame := sourceCallerInsertionRegisterLoop_attributeFrame initial registration
  have fields := sourceCallerDefaultFields_ofAttributes (frame.trans typed)
  have parentType := sourceCallerInsertionRegisterLoop_dictionaryType initial
    (sourceRedSeqStateRun_dictionaryTypes live init).1 registration
  obtain ⟨childCell,intervalCell,child,parent,parentTyped,childRows,intervalRows⟩ :=
    sourceRedSeqCompleteCallsHistory_fixedVertex_firstFiveReads current different domain
      fields.2.1 fields.2.2.1 parentType address reads (by rw [labelSame]; exact virtualLabel) coverage legal
  exact ⟨graph,childCell,intervalCell,labelSame,address,reads,child,parent,parentTyped,
    by simpa only [labelSame] using childRows,by simpa only [labelSame] using intervalRows⟩

end LNF.Reducible.DfsD3
