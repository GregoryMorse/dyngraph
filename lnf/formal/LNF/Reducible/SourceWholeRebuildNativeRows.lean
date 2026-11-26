module

public import LNF.Reducible.SourceWholeRebuildTreeRows
import LNF.Reducible.SourceWholeRebuildCompletedPosts

public section

/-! Native caller rows and actual node-to-cell layout are outputs of source
execution. No Jungle/clock semantic correspondence is asserted here. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

@[expose] def SourceRebuildNativeNodeRows (state : OwnedHeap) (tree children intervals : Nat) (node : Int) : Prop :=
  ∃ child values parents parent interval start post,
    readSubscript state.heap (.reference children) (.integer node) = some (.reference child) ∧
    state.owners child = some (.childList node) ∧ state.heap child = some (.array values) ∧
    readAttribute state.heap (.reference tree) "pred" = some (.reference parents) ∧
    readSubscript state.heap (.reference parents) (.integer node) = some (.integer parent) ∧
    readSubscript state.heap (.reference intervals) (.integer node) = some (.reference interval) ∧
    state.owners interval = some (.intervalList node) ∧
    state.heap interval = some (.array [.integer start,.integer post])

theorem sourceWholeRebuild_nativeStorageFields {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat} {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order before after) :
    MaintainedBackendStorage after layout.tree layout.successors intervals reverse graph ∧
      readAttribute after.heap (.reference layout.tree) "succ" = some (.reference layout.successors) := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    have current := sourceRebuildWhile_maintained storage loop
    have history := sourceRebuildWhile_history storage loop
    obtain ⟨order,attributes⟩ := sourceBackendSeed_attributes seed
    have looped := (maintainedHistory_attributeFrame attributes history).trans attributes
    have finalAttributes := (allocateOwned_existingObjects returnTuple _ _ looped).trans looped
    exact ⟨maintainedStorage_allocate current returnTuple,by
      simp [readAttribute,finalAttributes,constructorAttributes,attributePut]⟩

theorem sourceRedSeqRegistration_wholeRebuildNativeRows {V : Type u}
    {origin initialized registered seeded sourced after : OwnedHeap}
    {stateLayout : SourceRedSeqStateLayout} {treeLayout : TreeConstructorLayout}
    {nodes : List V} {edges : List (V × V)} {root : V} {label : Option V → Int}
    {sources allsources stack visited intervals reverse : Nat}
    (live : StorageLive origin) (rootLabel : label (some root) = 1)
    (virtualLabel : label none = 0) (injective : Function.Injective label)
    (covered : ∀ node : V, node ∈ nodes ∨ node = root)
    (init : SourceRedSeqStateRun stateLayout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop stateLayout (nodes.map (fun node => label (some node))) initialized registered)
    (seed : SourceCallerSeedEdges label stateLayout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (run : SourceWholeRebuildRun treeLayout sources stateLayout.successors allsources stack visited intervals reverse none sourced after) :
    ∀ node : V, SourceRebuildNativeNodeRows after treeLayout.tree treeLayout.successors intervals (label (some node)) := by
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,inputEntries,inputKeys,inputDictionary⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have storage := (sourceWholeRebuild_nativeStorageFields sourcedLive sourcedRegistry run).1
  have domains := sourceRedSeqRegistration_wholeRebuildTreeRows live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  have completed := sourceRedSeqRegistration_wholeRebuildCompletedIntervals live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  intro node
  obtain ⟨child,values,parents,parent,childRead,childOwned,childTyped,parentField,parentRead⟩ :=
    sourceRebuildTreeRowDomain_ownedReads storage (domains node)
  obtain ⟨interval,start,post,intervalRead,intervalOwned,intervalTyped⟩ := completed node
  exact ⟨child,values,parents,parent,interval,start,post,childRead,childOwned,childTyped,
    parentField,parentRead,intervalRead,intervalOwned,intervalTyped⟩

theorem sourceRebuildTreeRowDomains_childMemory {V : Type u} {state : OwnedHeap}
    {tree children intervals reverse graph : Nat} {label : V → Int}
    (storage : MaintainedBackendStorage state tree children intervals reverse graph)
    (field : readAttribute state.heap (.reference tree) "succ" = some (.reference children))
    (injective : Function.Injective label)
    (domains : ∀ node, SourceRebuildTreeRowDomain state.heap tree children (label node)) :
    ∃ layout : ChildLayout V, layout.label = label ∧ layout.tree = tree ∧ layout.dictionary = children ∧
      ∃ values, ChildMemory state.owners state.heap layout values := by
  classical
  have rows : ∀ node, ∃ cell values,
      readSubscript state.heap (.reference children) (.integer (label node)) = some (.reference cell) ∧
      state.owners cell = some (.childList (label node)) ∧ state.heap cell = some (.array values) := by
    intro node
    obtain ⟨cell,values,parents,parent,read,owned,typed,_,_⟩ := sourceRebuildTreeRowDomain_ownedReads storage (domains node)
    exact ⟨cell,values,read,owned,typed⟩
  let cell := fun node => Classical.choose (rows node)
  let values := fun node => Classical.choose (Classical.choose_spec (rows node))
  have facts := fun node => Classical.choose_spec (Classical.choose_spec (rows node))
  let layout : ChildLayout V := ⟨label,injective,tree,children,cell⟩
  obtain ⟨address,entries,order,reference,dictionaryTyped,dictionaryOwned⟩ := storage.core.children.dictionary
  have same : address = children := Value.reference.inj reference.symm
  subst address
  exact ⟨layout,rfl,rfl,rfl,values,field,⟨entries,order,dictionaryTyped⟩,(fun node => (facts node).1),(fun node => (facts node).2.2),
    storage.core.fields.owned,dictionaryOwned,(fun node => (facts node).2.1)⟩

theorem sourceRedSeqRegistration_wholeRebuildChildMemory {V : Type u}
    {origin initialized registered seeded sourced after : OwnedHeap}
    {stateLayout : SourceRedSeqStateLayout} {treeLayout : TreeConstructorLayout}
    {nodes : List V} {edges : List (V × V)} {root : V} {label : Option V → Int}
    {sources allsources stack visited intervals reverse : Nat}
    (live : StorageLive origin) (rootLabel : label (some root) = 1)
    (virtualLabel : label none = 0) (injective : Function.Injective label)
    (covered : ∀ node : V, node ∈ nodes ∨ node = root)
    (init : SourceRedSeqStateRun stateLayout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop stateLayout (nodes.map (fun node => label (some node))) initialized registered)
    (seed : SourceCallerSeedEdges label stateLayout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (run : SourceWholeRebuildRun treeLayout sources stateLayout.successors allsources stack visited intervals reverse none sourced after) :
    ∃ layout : ChildLayout V, layout.label = (fun node => label (some node)) ∧
      layout.tree = treeLayout.tree ∧ layout.dictionary = treeLayout.successors ∧
      ∃ values, ChildMemory after.owners after.heap layout values := by
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,inputEntries,inputKeys,inputDictionary⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  obtain ⟨storage,field⟩ := sourceWholeRebuild_nativeStorageFields sourcedLive sourcedRegistry run
  have domains := sourceRedSeqRegistration_wholeRebuildTreeRows live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  exact sourceRebuildTreeRowDomains_childMemory storage field
    (fun _ _ same => Option.some.inj (injective same)) domains

end LNF.Reducible.DfsD3
