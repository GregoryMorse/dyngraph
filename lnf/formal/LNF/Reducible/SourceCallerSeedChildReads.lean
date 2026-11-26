module

public import LNF.Reducible.SourceCallerRegistrationChildValues

public section

/-! Decode actual ordered registration rows on exact semantic labels. This
binds the live registration star, without asserting seeded DFS-Jungle validity. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem encodeNodes_of_valueRange {N : Type u} {label : N → Int} {values : List Value}
    (range : ∀ value, value ∈ values → ∃ node, value = .integer (label node)) :
    ∃ nodes, encodeNodes label nodes = values := by
  induction values with
  | nil => exact ⟨[],rfl⟩
  | cons value rest ih =>
    obtain ⟨node,same⟩ := range value (by simp)
    obtain ⟨nodes,encoded⟩ := ih (fun value member => range value (by simp [member]))
    refine ⟨node :: nodes,?_⟩
    change .integer (label node) :: encodeNodes label nodes = value :: rest
    rw [encoded,same]

theorem dfsRegistrationSnapshot_semanticChildren {V : Type u}
    {data : DfsSnapshotPayload}
    {vertices : List Int} {label : Option V → Int}
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (values : SnapshotChildValues data vertices)
    (consistent : SnapshotChildParentConsistency data.children data.parents)
    (unique : SnapshotUniqueChildLists data.children) (shape : SnapshotParentRootShape data)
    (injective : Function.Injective label) (virtualLabel : label none = 0)
    (scope : ∀ key, key ∈ vertices ↔ ∃ node : V, label (some node) = key) :
    ∃ children : Option V → List (Option V),
      (∀ node, data.children (label node) = some (encodeNodes label (children node))) ∧
      (∀ node, (encodeNodes label (children node)).Nodup) ∧
      (∀ source target, .integer (label target) ∈ encodeNodes label (children source) →
        registrationSourceParent target = some source) := by
  classical
  have coverage : ∀ node : Option V, label node = 0 ∨ label node ∈ vertices := by
    intro node
    cases node with
    | none => exact Or.inl virtualLabel
    | some node => exact Or.inr ((scope _).mpr ⟨node,rfl⟩)
  have decoded : ∀ node : Option V, ∃ row : List (Option V),
      data.children (label node) = some (encodeNodes label row) := by
    intro node
    have present := (invariant.childDomain (label node)).mpr (coverage node)
    cases read : data.children (label node) with
    | none => exact False.elim (present read)
    | some row =>
      have range : ∀ value, value ∈ row → ∃ target : Option V, value = .integer (label target) := by
        intro value member
        obtain ⟨key,registered,same⟩ := values _ row read value member
        obtain ⟨target,labelled⟩ := (scope key).mp registered
        exact ⟨some target,by simpa [labelled] using same⟩
      obtain ⟨nodes,encoded⟩ := encodeNodes_of_valueRange range
      exact ⟨nodes,by rw [encoded]⟩
  let children := fun node => Classical.choose (decoded node)
  have rows : ∀ node, data.children (label node) = some (encodeNodes label (children node)) :=
    fun node => Classical.choose_spec (decoded node)
  refine ⟨children,rows,?_,?_⟩
  · intro node
    exact unique _ _ (rows node)
  · intro source target member
    have parent := consistent _ _ (rows source) (label target) member
    cases target with
    | none =>
      have impossible := shape.1.symm.trans (by simpa [virtualLabel] using parent)
      cases impossible
    | some target =>
      have nonzero : label (some target) ≠ 0 := by
        intro zero
        have impossible : (some target : Option V) = none := injective (zero.trans virtualLabel.symm)
        cases impossible
      have present := (invariant.parentDomain _).mpr (Or.inr ((scope _).mpr ⟨target,rfl⟩))
      have equal := shape.2 _ nonzero present
      have zero := Value.integer.inj (Option.some.inj (parent.symm.trans equal))
      have sourceRoot : source = none := injective (zero.trans virtualLabel.symm)
      simp [registrationSourceParent,sourceRoot]

theorem sourceRedSeqStateRegistration_seedChildReads {V : Type u}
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
    ∃ childCell intervalCell : Option V → Nat, ∃ children : Option V → List (Option V),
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
      SnapshotChildValues data vertices ∧
      (∀ node, data.children (label node) = some (encodeNodes label (children node))) ∧
      (∀ node, (encodeNodes label (children node)).Nodup) ∧
      (∀ source target, .integer (label target) ∈ encodeNodes label (children source) →
        registrationSourceParent target = some source) ∧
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
  obtain ⟨data,vertices,reads,invariant,memory,coverage,virtual,members,consistent,unique,shape,values⟩ :=
    sourceRedSeqStateRegistration_childValues live (by decide) init nonzero registration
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
  obtain ⟨children,childRows,childUnique,childConsistent⟩ := dfsRegistrationSnapshot_semanticChildren
    invariant values consistent unique shape injective virtualLabel exactScope
  exact ⟨graph,successors,data,vertices,childCell,intervalCell,children,labelSame,address,graphReads,matching,
    seededMemory,domain,seededReads,invariant,exactScope,consistent,unique,shape,parentReads,level,values,childRows,childUnique,childConsistent,rows⟩

end LNF.Reducible.DfsD3
