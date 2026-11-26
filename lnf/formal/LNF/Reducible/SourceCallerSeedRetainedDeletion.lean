module

public import LNF.Reducible.SourceCallerRetainedNonTreeFields

public section
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqStateRegistration_seedRetainedDeletion_fields {V : Type}
    {origin initialized registered after : OwnedHeap} {caller : SourceRedSeqStateLayout}
    {nodes : List Int} {edges : List (V × V)} {root : V}
    (live : StorageLive origin) (init : SourceRedSeqStateRun caller 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop caller nodes initialized registered)
    (label : Option V → Int) (injective : Function.Injective label)
    (virtualLabel : label none = 0) (rootLabel : label (some root) = 1)
    (covered : ∀ node : V, label (some node) ∈ nodes ∨ label (some node) = 1)
    (scope : ∀ key, key ∈ nodes → ∃ node : V, label (some node) = key)
    (seed : SourceCallerSeedEdges label caller edges registered after)
    (source target : V) (window stack visited startupTime windowLow windowHigh : Nat) :
    ∃ layout : SourceLoopLayout (Option V), ∃ tree : HybridTree (Option V),
    ∃ successors : Option V → List (Option V),
      layout.children.label = label ∧ layout.children.tree = caller.dfs.tree ∧
      tree.parent = registrationSourceParent ∧
      (∀ a b : V, some b ∈ successors (some a) ↔ (a,b) ∈ edges) ∧
      (SurvivingSemanticIncidence successors root source target →
        ∀ capture produced, SourceRedSeqDeletionRun caller capture 1
          (label (some source)) (label (some target)) after produced (.returned true) →
        SourceJointCallerMemory produced caller ∧
        HierarchyMemory produced layout.children layout.parent tree ∧
        (∃ current, GraphInputReads produced.heap (loopGraphLayout layout) none current ∧
          ∀ a b : V, some b ∈ current (some a) ↔
            (a ≠ source ∨ b ≠ target) ∧ (a,b) ∈ edges) ∧
        OwnedTreeFrame after produced ∧ CallerClockPayloadFrame after produced ∧
        (∀ name, readAttribute produced.heap (.reference caller.dfs.tree) name =
          readAttribute after.heap (.reference caller.dfs.tree) name) ∧
        (∀ address role, after.owners address = some role →
          (role.isTree = true ∨ CallerClockPayloadRegion role) → ∀ key,
          readSubscript produced.heap (.reference address) key =
            readSubscript after.heap (.reference address) key)) := by
  obtain ⟨layout,tree,clock,env,successors,labelSame,treeAddress,childAddress,intAddress,revAddress,
    graphAddress,windowAddress,stackAddress,visitedAddress,parentSame,timeSame,lowSame,highSame,
    memory,graphReads,matching,call,reads,outer⟩ :=
    sourceRedSeqStateRegistration_seedOuterMemory live init registration label injective virtualLabel rootLabel
      covered scope seed (some source) (some target) window stack visited startupTime windowLow windowHigh
  obtain ⟨graph,seedGraph,graphLabel,graphDictionary,seedReads,seedMatching,seedMemory,domain⟩ :=
    sourceRedSeqStateRegistration_seedGraphInputReads live init registration label injective covered seed
  have nonTree : tree.parent (some target) ≠ some (some source) := by
    rw [parentSame]
    simp [registrationSourceParent]
  refine ⟨layout,tree,successors,labelSame,treeAddress,parentSame,matching,?_⟩
  intro incidence capture produced run
  have retained := sourceCallerGraphInputReads_survivingIncidence memory domain graphAddress graphReads incidence
  have actual : SourceRedSeqDeletionRun caller capture (layout.children.label (some root))
      (layout.children.label (some source)) (layout.children.label (some target)) after produced (.returned true) := by
    simpa only [labelSame,rootLabel] using run
  have result := sourceRedSeqDeletionRun_retainedNonTree_fields memory domain treeAddress childAddress
    intAddress revAddress graphAddress outer.hierarchy.hierarchy graphReads retained nonTree actual
  obtain ⟨current,currentReads,currentMembers⟩ := result.2.2.1
  exact ⟨result.1,result.2.1,⟨current,currentReads,by simpa only [matching] using currentMembers⟩,
    result.2.2.2.1,result.2.2.2.2.1,by simpa only [treeAddress] using result.2.2.2.2.2.1,
    result.2.2.2.2.2.2⟩

end LNF.Reducible.DfsD3
