module

import LNF.Reducible.SourceCallerConstructedParentReads
public import LNF.Reducible.SourceCallerRebuildVirtualRootParent
import LNF.Reducible.SourceCallerRebuildDecodedChildren
import LNF.Reducible.SourceRebuildChildCellFreshness
import LNF.Reducible.SourceRebuildScopedChildPayloads
import LNF.Reducible.SourceWholeRebuildChildFreshness
import LNF.Reducible.SourceWholeRebuildNativeRows

public section

/-! The virtual row and real caller rows share an executed Option-node layout.
    Python None at the virtual parent differs from integer zero at a real parent.
    Reverse incidence and acyclicity are not assumed or claimed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

private theorem decodedNodup {V : Type u} (label : V → Int) (nodes : List V)
    (encoded : (encodeNodes label nodes).Nodup) : nodes.Nodup := by
  induction nodes with
  | nil => simp
  | cons node rest ih =>
    have parts : .integer (label node) ∉ encodeNodes label rest ∧ (encodeNodes label rest).Nodup := by
      simpa only [encodeNodes,List.map_cons,List.nodup_cons] using encoded
    apply List.nodup_cons.mpr
    exact ⟨(by intro member; exact parts.1 (List.mem_map.mpr ⟨node,member,rfl⟩)),ih parts.2⟩

theorem sourceRedSeqRegistration_virtualRowMemory {V : Type u}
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
    ∃ childLayout : ChildLayout (Option V), ∃ parents : Nat,
    ∃ children : Option V → List (Option V), ∃ semanticParents : Option V → Option (Option V),
      childLayout.label = label ∧ childLayout.tree = treeLayout.tree ∧
      childLayout.dictionary = treeLayout.successors ∧
      ChildMemory after.owners after.heap childLayout (fun node => encodeNodes label (children node)) ∧
      readAttribute after.heap (.reference treeLayout.tree) "pred" = some (.reference parents) ∧
      after.owners parents = some .parentDictionary ∧
      (∀ node, readSubscript after.heap (.reference parents) (.integer (label node)) =
        some (sourceNodeValue label (semanticParents node))) ∧
      (∀ node, semanticParents node = none ↔ node = none) ∧
      (∀ source target, target ∈ children source → target ≠ none ∧ semanticParents target = some source) ∧
      (∀ source, (children source).Nodup) := by
  classical
  obtain ⟨realLayout,parents,realChildren,realParents,realLabel,realTree,realDictionary,
    realMemory,parentField,parentOwner,parentReads,realConsistent,realUnique⟩ :=
    sourceRedSeqRegistration_constructedParentReads live rootLabel virtualLabel injective
      covered init registration seed sourceArgument run
  obtain ⟨childData,parentData,childOrder,parentOrder,current,view,parentTyped,visitedTyped,sameKeys,frontier,consistent,unique,rows⟩ :=
    sourceRedSeqRegistration_constructedRowDomain live rootLabel virtualLabel injective
      covered init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have storage := (sourceWholeRebuild_nativeStorageFields sourcedLive sourcedRegistry run).1
  have rootPresent : childData 0 ≠ none := by
    intro absent
    exact ((frontier 0).mp absent).1 rfl
  obtain ⟨rootValues,rootData⟩ := Option.ne_none_iff_exists'.mp rootPresent
  obtain ⟨rootCell,rootRead,rootTyped⟩ := snapshotDictionaryLists_dataRead view rootData
  obtain ⟨ownedCell,ownedValues,reference,rootOwner,ownedTyped⟩ := storage.core.children.cells 0 _ rootRead
  have sameCell : rootCell = ownedCell := Value.reference.inj reference
  have rootOwned : after.owners rootCell = some (.childList 0) := by simpa only [sameCell] using rootOwner
  have fresh := (sourceWholeRebuild_reachableChildCellsFresh sourcedLive sourcedRegistry run).2
  have rootFresh := fresh 0 rootCell rootRead
  have payload := sourceRedSeqRegistration_wholeRebuildScopedPayloads live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  obtain ⟨rootChildren,rootEncoded,rootReal⟩ :=
    sourceRebuildScopedChildPayloadLabelDomain_decoded payload rootCell 0 rootFresh rootOwned
  obtain ⟨nilParents,nilField,nilOwner,nilTyped,nilRead⟩ :=
    sourceRedSeqRegistration_wholeRebuildVirtualRootParentRead live rootLabel virtualLabel injective
      covered init registration seed sourceArgument run
  have nilAddress : nilParents = parents := Value.reference.inj (Option.some.inj (nilField.symm.trans parentField))
  let cells : Option V → Nat := fun node => match node with | none => rootCell | some node => realLayout.cell node
  let children : Option V → List (Option V) := fun node => match node with
    | none => rootChildren | some node => (realChildren node).map some
  let semanticParents : Option V → Option (Option V) := fun node => match node with
    | none => none | some node => some (realParents node)
  let childLayout : ChildLayout (Option V) := ⟨label,injective,treeLayout.tree,treeLayout.successors,cells⟩
  have memory : ChildMemory after.owners after.heap childLayout (fun node => encodeNodes label (children node)) := by
    refine ⟨?_,⟨_,_,view.typed⟩,?_,?_,storage.core.fields.owned,?_,?_⟩
    · simpa only [childLayout,realTree,realDictionary] using realMemory.fieldRead
    · intro node
      cases node with
      | none => simpa only [childLayout,cells,virtualLabel] using rootRead
      | some node => simpa only [childLayout,cells,realLabel,realDictionary] using realMemory.cellRead node
    · intro node
      cases node with
      | none => exact rootEncoded
      | some node => simpa only [childLayout,cells,children,encodeNodes,List.map_map,Function.comp_def] using realMemory.arrays node
    · simpa only [childLayout,realDictionary] using realMemory.dictionaryOwned
    · intro node
      cases node with
      | none => simpa only [childLayout,cells,virtualLabel] using rootOwned
      | some node => simpa only [childLayout,cells,realLabel] using realMemory.cellsOwned node
  have fullReads : ∀ node, readSubscript after.heap (.reference parents) (.integer (label node)) =
      some (sourceNodeValue label (semanticParents node)) := by
    intro node
    cases node with
    | none => simpa only [semanticParents,sourceNodeValue,virtualLabel,nilAddress] using nilRead
    | some node => exact parentReads node
  have data : ∀ node, childData (label node) = some (encodeNodes label (children node)) := by
    intro node
    have entry : snapshotStoredEntries after.heap treeLayout.successors (label node) = some (.reference (cells node)) := by
      simpa only [readSubscript,view.typed,childLayout] using memory.cellRead node
    obtain ⟨cell,values,reference,typed,actual⟩ := view.cells _ _ entry
    have same : cells node = cell := Value.reference.inj reference
    have arrays := Option.some.inj ((memory.arrays node).symm.trans (by simpa only [childLayout,same] using typed))
    have valuesSame := Object.array.inj arrays
    simpa only [valuesSame] using actual
  have real : ∀ source target, target ∈ children source → target ≠ none := by
    intro source target member
    cases source with
    | none => exact rootReal target member
    | some source =>
      obtain ⟨node,_,equal⟩ := List.mem_map.mp member
      intro nil
      cases equal.trans nil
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
      exact Value.reference.inj (Option.some.inj (parentField.symm.trans field))
  have incidence : ∀ source target, target ∈ children source → target ≠ none ∧ semanticParents target = some source := by
    intro source target member
    have nonnil := real source target member
    refine ⟨nonnil,?_⟩
    cases target with
    | none => exact False.elim (nonnil rfl)
    | some target =>
      have encoded : Value.integer (label (some target)) ∈ encodeNodes label (children source) :=
        List.mem_map.mpr ⟨some target,member,rfl⟩
      have native := consistent _ _ (data source) _ encoded
      have actual : parentData (label (some target)) = some (.integer (label (realParents target))) := by
        simpa only [parentAddress,readSubscript,parentTyped] using parentReads target
      have equal := injective (Value.integer.inj (Option.some.inj (actual.symm.trans native)))
      exact congrArg some equal
  exact ⟨childLayout,parents,children,semanticParents,rfl,rfl,rfl,memory,parentField,parentOwner,
    fullReads,(by intro node; cases node <;> simp [semanticParents]),incidence,
    (by intro source; exact decodedNodup _ _ (unique _ _ (data source)))⟩

end LNF.Reducible.DfsD3
