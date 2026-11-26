module

public import LNF.Reducible.SourceCallerRegistrationClockShape

public section

/-! Ordered interval stamp and reverse-node observations decoded from actual
native registration payloads on the same seeded heap. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem dfsRegistrationSnapshot_semanticClock {V : Type u}
    {data : DfsSnapshotPayload} {vertices : List Int} {label : Option V → Int}
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (shape : SnapshotClockShape data vertices) (virtualLabel : label none = 0)
    (scope : ∀ key, key ∈ vertices ↔ ∃ node : V, label (some node) = key) :
    ∃ pre post : Option V → Nat, ∃ reverse : Nat → Option (Option V),
      (∀ node, data.intervals (label node) = some [.integer (pre node),.integer (post node)]) ∧
      (∀ stamp : Nat, data.reverse stamp = encodedClockNode label (reverse stamp)) := by
  classical
  have coverage : ∀ node : Option V, label node = 0 ∨ label node ∈ vertices := by
    intro node
    cases node with
    | none => exact Or.inl virtualLabel
    | some node => exact Or.inr ((scope _).mpr ⟨node,rfl⟩)
  have intervals : ∀ node : Option V, ∃ low high : Nat,
      data.intervals (label node) = some [.integer low,.integer high] := by
    intro node
    have present := (invariant.intervalDomain (label node)).mpr (coverage node)
    cases read : data.intervals (label node) with
    | none => exact False.elim (present read)
    | some row =>
      obtain ⟨low,high,same⟩ := shape.1 _ _ read
      exact ⟨low,high,by rw [← same]⟩
  have reverse : ∀ stamp : Nat, ∃ node : Option (Option V),
      data.reverse stamp = encodedClockNode label node := by
    intro stamp
    cases read : data.reverse stamp with
    | none => exact ⟨none,rfl⟩
    | some value =>
      obtain ⟨key,domain,same⟩ := shape.2 _ _ read
      rcases domain with zero | registered
      · exact ⟨some none,by simp [encodedClockNode,same,virtualLabel,zero]⟩
      · obtain ⟨node,labelled⟩ := (scope key).mp registered
        exact ⟨some (some node),by simp [encodedClockNode,same,labelled]⟩
  refine ⟨(fun node => Classical.choose (intervals node)),
    (fun node => Classical.choose (Classical.choose_spec (intervals node))),
    (fun stamp => Classical.choose (reverse stamp)),?_,?_⟩
  · intro node
    exact Classical.choose_spec (Classical.choose_spec (intervals node))
  · intro stamp
    exact Classical.choose_spec (reverse stamp)

theorem sourceRedSeqStateRegistration_seedClockReads {V : Type u}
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
    ∃ pre post : Option V → Nat, ∃ reverse : Nat → Option (Option V),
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
      SnapshotChildValues data vertices ∧ SnapshotClockShape data vertices ∧
      (∀ node, data.intervals (label node) = some [.integer (pre node),.integer (post node)]) ∧
      (∀ stamp : Nat, data.reverse stamp = encodedClockNode label (reverse stamp)) ∧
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
  obtain ⟨data,vertices,reads,invariant,memory,coverage,virtual,members,consistent,unique,shape,values,clock⟩ :=
    sourceRedSeqStateRegistration_clockShape live (by decide) init nonzero registration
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
  obtain ⟨pre,post,reverse,intervalRows,reverseRows⟩ := dfsRegistrationSnapshot_semanticClock invariant clock virtualLabel exactScope
  exact ⟨graph,successors,data,vertices,childCell,intervalCell,children,pre,post,reverse,labelSame,address,graphReads,matching,
    seededMemory,domain,seededReads,invariant,exactScope,consistent,unique,shape,parentReads,level,values,clock,intervalRows,reverseRows,childRows,childUnique,childConsistent,rows⟩

end LNF.Reducible.DfsD3
