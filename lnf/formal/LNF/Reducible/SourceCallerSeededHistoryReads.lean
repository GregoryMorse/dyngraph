module

public import LNF.Reducible.SourceCallerSeedEdges
import LNF.Reducible.SourceCallerSemanticGuardProduction
import LNF.Reducible.SourceCallerConstructorAttributes
import LNF.Reducible.SourceCallerConstructorDictionaryTypes
import LNF.Reducible.SourceCallerDefaultFieldHistory
import LNF.Reducible.SourceCallerEndpointDictionaryTypes
import LNF.Reducible.SourceCallerFixedVertexEntry
import LNF.Reducible.SourceCallerRegistrationKeyCoverage
import LNF.Reducible.SourceCallerTreeAttributeFrames

public section

/-! Seed graph reads composed with actual mixed caller histories. Seed additions
preserve native row coverage; semantic BEFORE configurations remain explicit. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceCallerSeedEdges_keyCoverageGraphFrame {V : Type u}
    {label : Option V → Int} {layout : SourceRedSeqStateLayout}
    {edges : List (V × V)} {before after : OwnedHeap}
    (memory : SourceJointCallerMemory before layout)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (run : SourceCallerSeedEdges label layout edges before after) :
    NonSetHeapFrame before.heap after.heap ∧ (
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none)) := by
  induction run with
  | done => exact ⟨by intro address object typed nonSet; rfl,coverage⟩
  | add head tail ih =>
    have frame := sourceCallerEdgeRun_nonSetFrame head
    obtain ⟨rest,covered⟩ := ih (sourceJointCallerMemory_edge memory head)
      (sourceCallerEdgeRun_keyCoverage memory coverage head)
    refine ⟨?_,covered⟩
    intro address object typed nonSet
    exact (rest _ _ ((frame _ _ typed nonSet).trans typed) nonSet).trans
      (frame _ _ typed nonSet)

theorem sourceRedSeqRegistration_seededJungleCalls_firstFiveGraphReads {V : Type u}
    {origin initialized registered seeded : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {nodes : List Int} {edges : List (V × V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (virtualLabel : label none = 0) (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (seed : SourceCallerSeedEdges label layout edges registered seeded) :
    ∃ graph : GraphSourceLayout (Option V), ∃ successors : Option V → List (Option V),
      graph.label = label ∧ graph.dictionary = layout.successors ∧
      GraphInputReads seeded.heap graph none successors ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) ∧
      ∀ (events : List (SourceSemanticCallerEvent V)) (after : OwnedHeap),
        SourceSemanticJungleCallsDomain graph layout root events
          (fun a b => (a,b) ∈ edges) seeded after →
        ∃ current : Option V → List (Option V),
          GraphInputReads after.heap graph none current ∧
          SourceSemanticCompleteCallsTrace events successors current ∧
          (∀ a b, some b ∈ current (some a) ↔
            sourceSemanticCallsEdges events (fun a b => (a,b) ∈ edges) a b) ∧
          ∃ childCell intervalCell : Option V → Nat,
            readAttribute after.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) ∧
            readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference layout.dfs.parents) ∧
            (∃ entries order, after.heap layout.dfs.parents = some (.dictionary entries order)) ∧
            (∀ node, readSubscript after.heap (.reference layout.dfs.successors) (.integer (label node)) = some (.reference (childCell node))) ∧
            (∀ node, readSubscript after.heap (.reference layout.intervals) (.integer (label node)) = some (.reference (intervalCell node))) := by
  have initial := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have registeredMemory := sourceCallerInsertionRegisterLoop_memory initial registration
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have coverage := sourceRedSeqStateRegistration_keyCoverage live different init registration
  obtain ⟨frame,seededCoverage⟩ := sourceCallerSeedEdges_keyCoverageGraphFrame registeredMemory coverage seed
  obtain ⟨graph,successors,labelSame,address,reads,matching,memory,domain⟩ :=
    sourceRedSeqStateRegistration_seedGraphInputReads live init registration label injective covered seed
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live init
  have registeredAttributes := (sourceCallerInsertionRegisterLoop_attributeFrame initial registration).trans typed
  have seededAttributes := (frame _ _ registeredAttributes trivial).trans registeredAttributes
  have fields := sourceCallerDefaultFields_ofAttributes seededAttributes
  obtain ⟨entries,parentOrder,parentTyped⟩ := sourceCallerInsertionRegisterLoop_dictionaryType initial
    (sourceRedSeqStateRun_dictionaryTypes live init).1 registration
  have seededParent := (frame _ _ parentTyped trivial).trans parentTyped
  refine ⟨graph,successors,labelSame,address,reads,matching,?_⟩
  intro events after legal
  obtain ⟨current,scope,currentReads,trace,currentMatching⟩ :=
    sourceSemanticJungleCallsDomain_nativeScope memory different domain address reads matching
      (by rw [labelSame]; exact rootLabel) legal
  obtain ⟨calls,nativeScope⟩ := sourceSemanticFixedVertexCallsDomain_completeCalls scope
  obtain ⟨childCell,intervalCell,child,parent,parentType,childRows,intervalRows⟩ :=
    sourceRedSeqCompleteCallsHistory_fixedVertex_firstFiveReads memory different domain
      fields.2.1 fields.2.2.1 ⟨entries,parentOrder,seededParent⟩ address reads
      (by rw [labelSame]; exact virtualLabel) seededCoverage nativeScope
  exact ⟨current,currentReads,trace,currentMatching,childCell,intervalCell,child,parent,parentType,
    by simpa only [labelSame] using childRows,by simpa only [labelSame] using intervalRows⟩

end LNF.Reducible.DfsD3
