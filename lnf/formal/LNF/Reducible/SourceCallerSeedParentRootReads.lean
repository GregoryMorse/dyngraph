module

public import LNF.Reducible.SourceCallerRegistrationParentRoot
import LNF.Reducible.SourceCallerConstructorAttributes
import LNF.Reducible.SourceCallerTreeAttributeFrames

public section

/-! Actual native parent values bind to the registered virtual-root star on the
same seed graph and row addresses. No seeded DFS-Jungle validity is asserted. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

@[expose] def registrationSourceParent {V : Type u} : Option V → Option (Option V)
  | none => none
  | some _ => some none

theorem dfsRegistrationSnapshot_semanticParentReads {V : Type u}
    {heap : Heap} {tree children intervals reverse : Nat} {data : DfsSnapshotPayload}
    {vertices : List Int} {label : Option V → Int}
    (reads : DfsSnapshotReads heap tree children intervals reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (shape : SnapshotParentRootShape data) (injective : Function.Injective label)
    (virtualLabel : label none = 0)
    (covered : ∀ node : V, label (some node) ∈ vertices) :
    ∃ address order, readAttribute heap (.reference tree) "pred" = some (.reference address) ∧
      heap address = some (.dictionary data.parents order) ∧
      (∀ node, readSubscript heap (.reference address) (.integer (label node)) =
        some (sourceNodeValue label (registrationSourceParent node))) ∧
      registrationSourceParent (none : Option V) = none ∧
      (∀ node : Option V, registrationSourceParent node = none → node = none) := by
  obtain ⟨address,field,typed⟩ := reads.parentsData
  refine ⟨address,data.parentOrder,field,typed,?_,rfl,?_⟩
  · intro node
    cases node with
    | none => simpa [readSubscript,typed,registrationSourceParent,sourceNodeValue,virtualLabel] using shape.1
    | some node =>
      have nonzero : label (some node) ≠ 0 := by
        intro zero
        have impossible : (some node : Option V) = none := injective (zero.trans virtualLabel.symm)
        cases impossible
      have present := (invariant.parentDomain (label (some node))).mpr (Or.inr (covered node))
      simpa [readSubscript,typed,registrationSourceParent,sourceNodeValue,virtualLabel] using
        shape.2 (label (some node)) nonzero present
  · intro node nilParent
    cases node with
    | none => rfl
    | some node => cases nilParent

theorem sourceCallerSeedEdges_attributeObject {V : Type u}
    {label : Option V → Int} {layout : SourceRedSeqStateLayout} {edges : List (V × V)}
    {before after : OwnedHeap} {entries : String → Option Value} {order : List String}
    (typed : before.heap layout.dfs.tree = some (.attributes entries order))
    (run : SourceCallerSeedEdges label layout edges before after) :
    after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  induction run with
  | done => rfl
  | add head tail ih =>
    have frame := sourceCallerEdgeRun_nonSetFrame head _ _ typed trivial
    exact (ih (frame.trans typed)).trans frame

theorem sourceRedSeqStateRegistration_levelTyped {V : Type u}
    {origin initialized registered after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {nodes : List Int} {root : Int} {label : Option V → Int} {edges : List (V × V)}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout root origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered after) :
    readAttribute after.heap (.reference layout.dfs.tree) "level" = none ∧
      LevelDictionaryTyped after.heap (.reference layout.dfs.tree) := by
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live init
  have memory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have registrationFrame := sourceCallerInsertionRegisterLoop_attributeFrame memory registration
  have registeredTyped := registrationFrame.trans typed
  have seedFrame := sourceCallerSeedEdges_attributeObject registeredTyped seed
  have absent : readAttribute after.heap (.reference layout.dfs.tree) "level" = none := by
    simp [readAttribute,seedFrame,registeredTyped,constructorAttributes,attributePut]
  refine ⟨absent,?_⟩
  intro receiver field
  rw [absent] at field
  cases field

theorem sourceRedSeqStateRegistration_seedParentRootReads {V : Type u}
    {origin initialized registered after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {nodes : List Int} {edges : List (V × V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (virtualLabel : label none = 0) (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (scope : ∀ key, key ∈ nodes → ∃ node : V, label (some node) = key)
    (seed : SourceCallerSeedEdges label layout edges registered after) :
    ∃ graph : GraphSourceLayout (Option V), ∃ successors data vertices,
    ∃ childCell intervalCell : Option V → Nat,
      graph.label = label ∧ graph.dictionary = layout.successors ∧
      GraphInputReads after.heap graph none successors ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) ∧
      SourceJointCallerMemory after layout ∧ SourceCallerGraphDomain after layout ∧
      DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data ∧
      DfsRegistrationSnapshotInvariant data vertices ∧
      (∀ key, key ∈ vertices ↔ ∃ node : V, label (some node) = key) ∧
      SnapshotChildParentConsistency data.children data.parents ∧
      SnapshotUniqueChildLists data.children ∧
      SnapshotParentRootShape data ∧
      (∃ address order, readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference address) ∧
        after.heap address = some (.dictionary data.parents order) ∧
        (∀ node, readSubscript after.heap (.reference address) (.integer (label node)) =
          some (sourceNodeValue label (registrationSourceParent node))) ∧
        registrationSourceParent (none : Option V) = none ∧
        (∀ node : Option V, registrationSourceParent node = none → node = none)) ∧
      LevelDictionaryTyped after.heap (.reference layout.dfs.tree) ∧
      ∀ node, ∃ childValues intervalValues,
        data.children (label node) = some childValues ∧
        data.intervals (label node) = some intervalValues ∧
        readSubscript after.heap (.reference layout.dfs.successors) (.integer (label node)) = some (.reference (childCell node)) ∧
        after.heap (childCell node) = some (.array childValues) ∧
        readSubscript after.heap (.reference layout.intervals) (.integer (label node)) = some (.reference (intervalCell node)) ∧
        after.heap (intervalCell node) = some (.array intervalValues) := by
  have nonzero : ∀ key, key ∈ nodes → key ≠ 0 := by
    intro key member zero
    obtain ⟨node,same⟩ := scope key member
    have impossible : (some node : Option V) = none := injective (same.trans (zero.trans virtualLabel.symm))
    cases impossible
  obtain ⟨data,vertices,reads,invariant,memory,coverage,virtual,members,consistent,unique,shape⟩ :=
    sourceRedSeqStateRegistration_parentRootReads live (by decide) init nonzero registration
  have seededReads := sourceCallerSeedEdges_snapshotReads reads seed
  have exactScope : ∀ key, key ∈ vertices ↔ ∃ node : V, label (some node) = key := by
    intro key
    rw [members]
    constructor
    · intro present
      rcases present with atRoot | registered
      · exact ⟨root,rootLabel.trans atRoot.symm⟩
      · exact scope key registered
    · rintro ⟨node,same⟩
      rw [← same]
      exact (covered node).elim Or.inr Or.inl
  have nativeCoverage : ∀ node : Option V, label node = 0 ∨ label node ∈ vertices := by
    intro node
    cases node with
    | none => exact Or.inl virtualLabel
    | some node => exact Or.inr ((exactScope _).mpr ⟨node,rfl⟩)
  obtain ⟨childCell,intervalCell,rows⟩ := dfsRegistrationSnapshot_semanticRows seededReads invariant nativeCoverage
  obtain ⟨graph,successors,labelSame,address,graphReads,matching,seededMemory,domain⟩ :=
    sourceRedSeqStateRegistration_seedGraphInputReads live init registration label injective covered seed
  have parentReads := dfsRegistrationSnapshot_semanticParentReads seededReads invariant shape injective virtualLabel
    (fun node => (exactScope _).mpr ⟨node,rfl⟩)
  have level := (sourceRedSeqStateRegistration_levelTyped live init registration seed).2
  exact ⟨graph,successors,data,vertices,childCell,intervalCell,labelSame,address,graphReads,matching,
    seededMemory,domain,seededReads,invariant,exactScope,consistent,unique,shape,parentReads,level,rows⟩



end LNF.Reducible.DfsD3
