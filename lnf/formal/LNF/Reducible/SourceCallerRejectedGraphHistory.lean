module

import LNF.Reducible.SourceCallerSeedInsertionRollback
import LNF.Reducible.SourceCallerRejectedGraphInput
import LNF.Reducible.SourceCallerRetainedNonTreeFields
public import LNF.Reducible.SourceCallerSeedSnapshotReads

public section

/-! Chronological complete rejected calls on fixed semantic vertices. Conditions
are BEFORE semantic edge absence and endpoint incidence, not desired outputs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceCallerGraphInputReads_retainedRejected {V : Type u}
    {before after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {root source target : V} {capture : SourceLnfClosureCapture}
    (memory : SourceJointCallerMemory before caller)
    (different : caller.successors ≠ caller.predecessors)
    (domain : SourceCallerGraphDomain before caller)
    (graphAddress : graph.dictionary = caller.successors)
    (graphReads : GraphInputReads before.heap graph none successors)
    (rootLabel : graph.label (some root) = 1)
    (absent : some target ∉ successors (some source))
    (retained : ∀ node ∈ [source,target], node = root ∨ ∃ a b : V,
      (a = node ∨ b = node) ∧ some b ∈ successors (some a))
    (run : SourceRedSeqInsertionRun caller capture (graph.label (some source)) (graph.label (some target))
      before after (.returned false)) :
    SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller ∧
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      (∀ a b : V, some b ∈ current (some a) ↔ some b ∈ successors (some a)) := by
  let label := graph.label
  have graphLabel : graph.label = label := rfl
  have missing := absent
  obtain ⟨successor,predecessor,succRead,predRead,succAbsent,predAbsent⟩ :=
    sourceCallerGraphInputReads_absentEdge memory domain graphAddress graphReads missing
  have incidence : SurvivingSemanticIncidence successors root source target := by
    intro node member
    rcases retained node member with atRoot | ⟨a,b,incident,edge⟩
    · exact Or.inl atRoot
    · have survives : a ≠ source ∨ b ≠ target := by
        by_cases first : a = source
        · exact Or.inr (by intro second; subst a; subst b; exact absent edge)
        · exact Or.inl first
      exact Or.inr ⟨a,b,incident,survives,edge⟩
  have nativeIncidence := sourceCallerGraphInputReads_survivingIncidence memory domain graphAddress graphReads incidence
  have currentRetained : ∀ node ∈ [label (some source),label (some target)], node = 1 ∨ ∃ dictionary cell neighbor,
      (dictionary = caller.successors ∨ dictionary = caller.predecessors) ∧
      readSubscript before.heap (.reference dictionary) (.integer node) = some (.reference cell) ∧
      nativeSetMembers before.heap cell neighbor := by
    intro node member
    have member' : node ∈ [graph.label (some source),graph.label (some target)] := by simpa only [graphLabel] using member
    rcases nativeIncidence node member' with atRoot | ⟨dictionary,cell,neighbor,selected,read,incident⟩
    · exact Or.inl (by simpa only [graphLabel,rootLabel] using atRoot)
    · exact Or.inr ⟨dictionary,cell,neighbor,selected.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),read,incident⟩
  have present : ∀ node ∈ [label (some source),label (some target)],
      sourceGraphKeyContains before.heap caller.successors node = some true := by
    intro node member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · have read := graphReads.cellRead (some source) (by simp)
      have read' : readSubscript before.heap (.reference caller.successors) (.integer (label (some source))) = some (.reference (graph.cell (some source))) := by simpa only [graphAddress,graphLabel] using read
      exact sourceGraphKeyContains_reference memory.storage.successors.typed read'
    · have read := graphReads.cellRead (some target) (by simp)
      have read' : readSubscript before.heap (.reference caller.successors) (.integer (label (some target))) = some (.reference (graph.cell (some target))) := by simpa only [graphAddress,graphLabel] using read
      exact sourceGraphKeyContains_reference memory.storage.successors.typed read'
  have result := sourceRedSeqInsertionRun_retainedRejected_semanticGraphInputReads
    memory present currentRetained succRead predRead succAbsent predAbsent different domain graphAddress graphReads run rfl
  obtain ⟨current,currentReads,members,data,beforeReads,afterReads⟩ := result.2.2
  exact ⟨result.1,result.2.1,current,currentReads,fun a b => members (some a) (by simp) (some b)⟩

inductive SourceRetainedRejectedCalls {V : Type u} (label : Option V → Int)
    (caller : SourceRedSeqStateLayout) (root : V) (edges : List (V × V)) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceRetainedRejectedCalls label caller root edges state state
  | step {before middle after : OwnedHeap} {source target : V} {capture : SourceLnfClosureCapture}
      (absent : (source,target) ∉ edges)
      (retained : ∀ node ∈ [source,target], node = root ∨ ∃ a b : V,
        (a = node ∨ b = node) ∧ (a,b) ∈ edges)
      (head : SourceRedSeqInsertionRun caller capture (label (some source)) (label (some target)) before middle (.returned false))
      (tail : SourceRetainedRejectedCalls label caller root edges middle after) :
      SourceRetainedRejectedCalls label caller root edges before after

theorem sourceRetainedRejectedCalls_semanticGraphInputReads {V : Type u}
    {before after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {graph : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {root : V} {edges : List (V × V)}
    (memory : SourceJointCallerMemory before caller)
    (different : caller.successors ≠ caller.predecessors)
    (domain : SourceCallerGraphDomain before caller)
    (address : graph.dictionary = caller.successors)
    (reads : GraphInputReads before.heap graph none successors)
    (rootLabel : graph.label (some root) = 1)
    (matching : ∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges)
    (calls : SourceRetainedRejectedCalls graph.label caller root edges before after) :
    SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller ∧
    ∃ current : Option V → List (Option V), GraphInputReads after.heap graph none current ∧
      (∀ a b : V, some b ∈ current (some a) ↔ (a,b) ∈ edges) := by
  induction calls generalizing successors with
  | done => exact ⟨memory,domain,successors,reads,matching⟩
  | @step before middle after source target capture absent retained head tail ih =>
    have missing : some target ∉ successors (some source) := by
      intro member; exact absent ((matching source target).mp member)
    have incidence : ∀ node ∈ [source,target], node = root ∨ ∃ a b : V,
        (a = node ∨ b = node) ∧ some b ∈ successors (some a) := by
      intro node member
      rcases retained node member with atRoot | ⟨a,b,incident,edge⟩
      · exact Or.inl atRoot
      · exact Or.inr ⟨a,b,incident,(matching a b).mpr edge⟩
    obtain ⟨currentMemory,currentDomain,current,currentReads,members⟩ :=
      sourceCallerGraphInputReads_retainedRejected memory different domain address reads rootLabel missing incidence head
    exact ih currentMemory currentDomain currentReads (fun a b => (members a b).trans (matching a b))

theorem sourceRedSeqStateRegistration_rejectedCalls_semanticGraphInputReads {V : Type u}
    {origin initialized registered seeded after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {nodes : List Int} {edges : List (V × V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun caller 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop caller nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (seed : SourceCallerSeedEdges label caller edges registered seeded)
    (calls : SourceRetainedRejectedCalls label caller root edges seeded after) :
    ∃ graph : GraphSourceLayout (Option V), ∃ current,
      graph.label = label ∧ graph.dictionary = caller.successors ∧
      SourceJointCallerMemory after caller ∧ SourceCallerGraphDomain after caller ∧
      GraphInputReads after.heap graph none current ∧
      (∀ a b : V, some b ∈ current (some a) ↔ (a,b) ∈ edges) := by
  obtain ⟨graph,successors,labelSame,address,reads,matching,memory,domain⟩ :=
    sourceRedSeqStateRegistration_seedGraphInputReads live init registration label injective covered seed
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have actual : SourceRetainedRejectedCalls graph.label caller root edges seeded after := by
    simpa only [labelSame] using calls
  obtain ⟨currentMemory,currentDomain,current,currentReads,members⟩ :=
    sourceRetainedRejectedCalls_semanticGraphInputReads memory different domain address reads
      (by simpa only [labelSame] using rootLabel) matching actual
  exact ⟨graph,current,labelSame,address,currentMemory,currentDomain,currentReads,members⟩

end LNF.Reducible.DfsD3
