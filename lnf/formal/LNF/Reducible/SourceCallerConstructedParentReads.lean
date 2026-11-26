module

public import LNF.Reducible.SourceCallerConstructedRowDomain
import LNF.Reducible.SourceCallerRebuildDecodedParents
import LNF.Reducible.SourceCallerRebuildDecodedChildren
import LNF.Reducible.SourceWholeRebuildNativeRows

public section

/-! Actual native consistency binds decoded caller children to the same decoded
    parent map. Lists remain unique. Reverse incidence and acyclicity are separate. -/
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

theorem sourceRebuildConstructedConsistency_decoded {V : Type u}
    {state : OwnedHeap} {layout : ChildLayout V} {label : Option V → Int}
    {children : V → List V} {semanticParents : V → Option V} {parents : Nat}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int}
    (labelSame : layout.label = fun node => label (some node))
    (injective : Function.Injective label)
    (memory : ChildMemory state.owners state.heap layout (fun node => encodeNodes (fun n => label (some n)) (children node)))
    (view : SnapshotDictionaryLists state.heap layout.dictionary childData childOrder)
    (parentTyped : state.heap parents = some (.dictionary parentData parentOrder))
    (parentReads : ∀ node : V, readSubscript state.heap (.reference parents) (.integer (label (some node))) =
      some (.integer (label (semanticParents node))))
    (consistent : SnapshotChildParentConsistency childData parentData)
    (unique : SnapshotUniqueChildLists childData) :
    (∀ source target : V, target ∈ children source → semanticParents target = some source) ∧
    (∀ source : V, (children source).Nodup) := by
  have data : ∀ node : V, childData (label (some node)) =
      some (encodeNodes (fun n => label (some n)) (children node)) := by
    intro node
    have entry : snapshotStoredEntries state.heap layout.dictionary (label (some node)) =
        some (.reference (layout.cell node)) := by
      simpa only [labelSame,readSubscript,view.typed] using memory.cellRead node
    obtain ⟨cell,values,reference,typed,actual⟩ := view.cells _ _ entry
    have same : layout.cell node = cell := Value.reference.inj reference
    have arrays := Option.some.inj ((memory.arrays node).symm.trans (by simpa only [same] using typed))
    have valuesSame := Object.array.inj arrays
    simpa only [valuesSame] using actual
  constructor
  · intro source target member
    have encoded : Value.integer (label (some target)) ∈ encodeNodes (fun n => label (some n)) (children source) :=
      List.mem_map.mpr ⟨target,member,rfl⟩
    have native := consistent _ _ (data source) _ encoded
    have read : parentData (label (some target)) = some (.integer (label (semanticParents target))) := by
      simpa only [readSubscript,parentTyped] using parentReads target
    exact injective (Value.integer.inj (Option.some.inj (read.symm.trans native)))
  · intro source
    exact decodedNodup _ _ (unique _ _ (data source))

theorem sourceRedSeqRegistration_constructedParentReads {V : Type u}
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
    ∃ childLayout : ChildLayout V, ∃ parents : Nat,
    ∃ children : V → List V, ∃ semanticParents : V → Option V,
      childLayout.label = (fun node => label (some node)) ∧
      childLayout.tree = treeLayout.tree ∧ childLayout.dictionary = treeLayout.successors ∧
      ChildMemory after.owners after.heap childLayout
        (fun node => encodeNodes (fun n => label (some n)) (children node)) ∧
      readAttribute after.heap (.reference treeLayout.tree) "pred" = some (.reference parents) ∧
      after.owners parents = some .parentDictionary ∧
      (∀ node : V, readSubscript after.heap (.reference parents) (.integer (label (some node))) =
        some (.integer (label (semanticParents node)))) ∧
      (∀ source target : V, target ∈ children source → semanticParents target = some source) ∧
      (∀ source : V, (children source).Nodup) := by
  obtain ⟨childLayout,childLabel,childTree,childDictionary,children,childMemory,fresh⟩ :=
    sourceRedSeqRegistration_wholeRebuildDecodedChildMemory live rootLabel virtualLabel injective
      covered init registration seed sourceArgument run
  obtain ⟨parents,semanticParents,parentField,parentOwner,parentTyped,parentReads⟩ :=
    sourceRedSeqRegistration_wholeRebuildDecodedParentMemory live rootLabel virtualLabel injective
      covered init registration seed sourceArgument run
  obtain ⟨childData,parentData,childOrder,parentOrder,current,view,parentDictionary,visitedTyped,sameKeys,frontier,consistent,unique,rows⟩ :=
    sourceRedSeqRegistration_constructedRowDomain live rootLabel virtualLabel injective
      covered init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have storage := (sourceWholeRebuild_nativeStorageFields sourcedLive sourcedRegistry run).1
  have field : readAttribute after.heap (.reference treeLayout.tree) "pred" = some (.reference treeLayout.parents) := by
    cases run with
    | rebuild setup seedRun loop returnTuple =>
      have constructedStorage := sourceRebuildSetupSeed_maintained sourcedLive sourcedRegistry setup seedRun
      have history := sourceRebuildWhile_history constructedStorage loop
      obtain ⟨order,attributes⟩ := sourceBackendSeed_attributes seedRun
      have looped := (maintainedHistory_attributeFrame attributes history).trans attributes
      have finalAttributes := (allocateOwned_existingObjects returnTuple _ _ looped).trans looped
      simp [readAttribute,finalAttributes,constructorAttributes,attributePut]
  have same : parents = treeLayout.parents := by
    exact Value.reference.inj (Option.some.inj (parentField.symm.trans field))
  have semantic := sourceRebuildConstructedConsistency_decoded childLabel injective childMemory
    (by simpa only [childDictionary] using view)
    (by simpa only [same] using parentDictionary) parentReads consistent unique
  exact ⟨childLayout,parents,children,semanticParents,childLabel,childTree,childDictionary,
    childMemory,parentField,parentOwner,parentReads,semantic.1,semantic.2⟩

end LNF.Reducible.DfsD3
