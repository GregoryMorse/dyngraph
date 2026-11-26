module

import LNF.Reducible.SourceCallerRegistrationConsistency
public import LNF.Reducible.SourceCallerSeedSnapshotReads

public section

/-! One caller layout: actual constructor, guarded registrations and paired seed
stages derive native row consistency/uniqueness and semantic row addresses.
This does not assert DFS Jungle validity for the seeded graph. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqStateRegistration_seedSnapshotConsistency {V : Type u}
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
  obtain ⟨data,vertices,reads,invariant,memory,coverage,virtual,members,consistent,unique⟩ :=
    sourceRedSeqStateRegistration_snapshotConsistency live (by decide) init nonzero registration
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
  exact ⟨graph,successors,data,vertices,childCell,intervalCell,labelSame,address,graphReads,matching,
    seededMemory,domain,seededReads,invariant,exactScope,consistent,unique,rows⟩


end LNF.Reducible.DfsD3
