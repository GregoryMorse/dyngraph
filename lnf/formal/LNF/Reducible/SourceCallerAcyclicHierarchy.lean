module

public import LNF.Reducible.SourceWholeRebuildParentAcyclic
import LNF.Reducible.SourceCallerBidirectionalHierarchy
import LNF.Jungle

public section

/-! Native rank decodes on the same actual caller hierarchy. Strict rank and
    the unique nil root yield spanning by natural-number induction, then the
    exact paper parentEdge relation. Jungle clocks remain a separate clause. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal
universe u

theorem graphHierarchy_parentRank {N : Type u}
    {after : OwnedHeap} {layout : ChildLayout N} {parents : Nat} {root : N} {tree : HybridTree N}
    {parentData : Int → Option Value} {parentOrder : List Int}
    (hierarchy : GraphHierarchy after layout parents root tree)
    (typed : after.heap parents = some (.dictionary parentData parentOrder))
    (ranked : SnapshotParentRank parentData) :
    ∃ rank : N → Nat, ∀ target source, tree.parent target = some source → rank source < rank target := by
  obtain ⟨rank,strict⟩ := ranked
  refine ⟨fun node => rank (layout.label node),?_⟩
  intro target source parent
  apply strict
  simpa only [readSubscript,typed,parent,sourceNodeValue] using hierarchy.hierarchy.parentReads target

theorem hybridParentRank_noBackPath {N : Type u} {tree : HybridTree N} {rank : N → Nat}
    (strict : ∀ target source, tree.parent target = some source → rank source < rank target) :
    ∀ source target, tree.parent target = some source →
      ¬ Reach (fun a b => tree.parent b = some a) target source := by
  have monotone : ∀ {a b}, Reach (fun a b => tree.parent b = some a) a b → rank a ≤ rank b := by
    intro a b walk
    induction walk with
    | refl => exact Nat.le_refl _
    | @tail p q history edge ih => exact Nat.le_trans ih (Nat.le_of_lt (strict q p edge))
  intro source target edge walk
  exact (Nat.not_le_of_gt (strict target source edge)) (monotone walk)

theorem hybridParentRank_rooted {N : Type u} {tree : HybridTree N} {root : N} {rank : N → Nat}
    (strict : ∀ target source, tree.parent target = some source → rank source < rank target)
    (nilOnlyRoot : ∀ node, tree.parent node = none ↔ node = root) :
    ∀ node, Reach (fun a b => tree.parent b = some a) root node := by
  have all : ∀ bound node, rank node = bound → Reach (fun a b => tree.parent b = some a) root node := by
    intro bound
    induction bound using Nat.strongRecOn with
    | ind bound ih =>
      intro node actual
      cases parent : tree.parent node with
      | none =>
        have same := (nilOnlyRoot node).mp parent
        subst node
        exact Reach.refl
      | some source =>
        have smaller : rank source < bound := by simpa only [actual] using strict node source parent
        exact Reach.tail (ih (rank source) smaller source rfl) parent
  intro node
  exact all (rank node) node rfl

theorem hybridRooted_paperSpans {V : Type u} {tree : HybridTree (Option V)}
    (nilOnlyRoot : ∀ node, tree.parent node = none ↔ node = none)
    (rooted : ∀ node, Reach (fun a b => tree.parent b = some a) none node) :
    ∃ parent : V → Option V,
      (∀ node, tree.parent (some node) = some (parent node)) ∧
      (∀ node, Reach (LNF.parentEdge parent) none (some node)) := by
  let parent : V → Option V := fun node => (tree.parent (some node)).getD none
  have reads : ∀ node, tree.parent (some node) = some (parent node) := by
    intro node
    cases actual : tree.parent (some node) with
    | none => have impossible := (nilOnlyRoot (some node)).mp actual; cases impossible
    | some value => simp only [parent,actual,Option.getD_some]
  refine ⟨parent,reads,?_⟩
  intro node
  apply reach_mono (fun a b edge => ?_) (rooted (some node))
  cases b with
  | none =>
    have nil := (nilOnlyRoot none).mpr rfl
    rw [nil] at edge
    cases edge
  | some target =>
    have same : parent target = a := Option.some.inj ((reads target).symm.trans edge)
    exact ⟨target,rfl,same⟩

theorem sourceRedSeqRegistration_constructedAcyclicHierarchy {V : Type u}
    {origin initialized registered seeded sourced after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {treeLayout : TreeConstructorLayout}
    {nodes : List V} {edges : List (V × V)} {label : Option V → Int} {root : V}
    {sources allsources stack visited intervals reverse : Nat}
    (live : StorageLive origin) (rootLabel : label (some root) = 1)
    (virtualLabel : label none = 0) (injective : Function.Injective label)
    (covered : ∀ node : V, node ∈ nodes ∨ node = root)
    (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout (nodes.map (fun node => label (some node))) initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (run : SourceWholeRebuildRun treeLayout sources layout.successors allsources stack visited intervals reverse none sourced after) :
    ∃ childLayout : ChildLayout (Option V), ∃ parents : Nat, ∃ tree : HybridTree (Option V),
      childLayout.label = label ∧ childLayout.tree = treeLayout.tree ∧
      childLayout.dictionary = treeLayout.successors ∧
      GraphHierarchy after childLayout parents none tree ∧
      (∀ node, tree.parent node = none ↔ node = none) ∧
      (∀ target source, tree.parent target = some source ↔ target ∈ tree.children source) ∧
      (∃ rank : Option V → Nat, ∀ target source, tree.parent target = some source → rank source < rank target) ∧
      (∀ source target, tree.parent target = some source →
        ¬ Reach (fun a b => tree.parent b = some a) target source) ∧
      (∀ node, Reach (fun a b => tree.parent b = some a) none node) ∧
      (∃ parent : V → Option V, (∀ node, tree.parent (some node) = some (parent node)) ∧
        (∀ node, Reach (LNF.parentEdge parent) none (some node))) := by
  obtain ⟨childLayout,parents,tree,labelSame,treeSame,dictionarySame,hierarchy,nilOnlyRoot,incidence⟩ :=
    sourceRedSeqRegistration_constructedBidirectionalHierarchy live rootLabel virtualLabel injective
      covered init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  obtain ⟨childData,parentData,childOrder,parentOrder,current,view,parentTyped,_,_,_,_,_,reverseIncidence,ranked⟩ :=
    sourceWholeRebuild_parentAcyclic sourcedLive sourcedRegistry run
  have parentAddress : parents = treeLayout.parents := by
    cases run with
    | rebuild setup seedRun loop returnTuple =>
      have constructedStorage := sourceRebuildSetupSeed_maintained sourcedLive sourcedRegistry setup seedRun
      have history := sourceRebuildWhile_history constructedStorage loop
      obtain ⟨order,attributes⟩ := sourceBackendSeed_attributes seedRun
      have looped := (maintainedHistory_attributeFrame attributes history).trans attributes
      have finalAttributes := (allocateOwned_existingObjects returnTuple _ _ looped).trans looped
      have field : readAttribute after.heap (.reference treeLayout.tree) "pred" = some (.reference treeLayout.parents) := by
        simp [readAttribute,finalAttributes,constructorAttributes,attributePut]
      have actual := hierarchy.hierarchy.parentField
      rw [treeSame] at actual
      exact Value.reference.inj (Option.some.inj (actual.symm.trans field))
  obtain ⟨rank,strict⟩ := graphHierarchy_parentRank hierarchy
    (by simpa only [parentAddress] using parentTyped) ranked
  have rooted := hybridParentRank_rooted strict nilOnlyRoot
  exact ⟨childLayout,parents,tree,labelSame,treeSame,dictionarySame,hierarchy,nilOnlyRoot,incidence,
    ⟨rank,strict⟩,hybridParentRank_noBackPath strict,rooted,hybridRooted_paperSpans nilOnlyRoot rooted⟩

end LNF.Reducible.DfsD3
