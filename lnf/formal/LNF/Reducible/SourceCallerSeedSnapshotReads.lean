module

public import LNF.Reducible.SourceCallerConstructorSnapshot
public import LNF.Reducible.SourceCallerSeedEdges
import LNF.Reducible.SourceDfsCallerReadFrames

public section

/-! The same actual registered/seeded caller yields graph input and six native
snapshot fields, with semantic labels and actual child/interval row addresses.
Seed graph representation does not assert DFS jungle validity for seed edges. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceCallerSeedEdges_snapshotReads {V : Type u}
    {label : Option V → Int} {layout : SourceRedSeqStateLayout}
    {edges : List (V × V)} {before after : OwnedHeap} {data : DfsSnapshotPayload}
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (run : SourceCallerSeedEdges label layout edges before after) :
    DfsSnapshotReads after.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data := by
  induction run with
  | done => exact reads
  | add head tail ih => exact ih (sourceCallerEdgeRun_dfsReads reads head)

theorem dfsRegistrationSnapshot_semanticRows {N : Type u}
    {heap : Heap} {tree children intervals reverse : Nat} {data : DfsSnapshotPayload}
    {vertices : List Int} {label : N → Int}
    (reads : DfsSnapshotReads heap tree children intervals reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (covered : ∀ node, label node = 0 ∨ label node ∈ vertices) :
    ∃ childCell intervalCell : N → Nat, ∀ node, ∃ childValues intervalValues,
      data.children (label node) = some childValues ∧
      data.intervals (label node) = some intervalValues ∧
      readSubscript heap (.reference children) (.integer (label node)) = some (.reference (childCell node)) ∧
      heap (childCell node) = some (.array childValues) ∧
      readSubscript heap (.reference intervals) (.integer (label node)) = some (.reference (intervalCell node)) ∧
      heap (intervalCell node) = some (.array intervalValues) := by
  classical
  have rows : ∀ node, ∃ childCell intervalCell : Nat, ∃ childValues intervalValues,
      data.children (label node) = some childValues ∧
      data.intervals (label node) = some intervalValues ∧
      readSubscript heap (.reference children) (.integer (label node)) = some (.reference childCell) ∧
      heap childCell = some (.array childValues) ∧
      readSubscript heap (.reference intervals) (.integer (label node)) = some (.reference intervalCell) ∧
      heap intervalCell = some (.array intervalValues) := by
    intro node
    have childPresent := (invariant.childDomain (label node)).mpr (covered node)
    have intervalPresent := (invariant.intervalDomain (label node)).mpr (covered node)
    cases childRead : data.children (label node) with
    | none => exact False.elim (childPresent childRead)
    | some childValues =>
      cases intervalRead : data.intervals (label node) with
      | none => exact False.elim (intervalPresent intervalRead)
      | some intervalValues =>
        obtain ⟨childCell,childRef,childTyped⟩ := snapshotDictionaryLists_dataRead reads.childrenData childRead
        obtain ⟨intervalCell,intervalRef,intervalTyped⟩ := snapshotDictionaryLists_dataRead reads.intervalData intervalRead
        exact ⟨childCell,intervalCell,childValues,intervalValues,rfl,rfl,
          childRef,childTyped,intervalRef,intervalTyped⟩
  let childCell := fun node => Classical.choose (rows node)
  let intervalCell := fun node => Classical.choose (Classical.choose_spec (rows node))
  exact ⟨childCell,intervalCell,fun node => Classical.choose_spec (Classical.choose_spec (rows node))⟩

theorem sourceRedSeqStateRegistration_seedSnapshotGraphInputReads {V : Type u}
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
  obtain ⟨data,vertices,reads,invariant,memory,coverage,virtual,members⟩ :=
    sourceRedSeqStateRun_registerLoop_snapshotState live (by decide) init nonzero registration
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
    seededMemory,domain,seededReads,invariant,exactScope,rows⟩

end LNF.Reducible.DfsD3
