module

public import LNF.Reducible.SourceCallerVirtualRowMemory
import LNF.Reducible.SourceDfsGraphHierarchy
import LNF.Reducible.SourceWholeRebuildNativeRows

public section

/-! Actual whole native rebuild constructs the heap GraphHierarchy certificate.
    This certificate is one-directional child/parent incidence and owned reads;
    it does not assert reverse incidence, acyclicity or Jungle/clock semantics. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

private theorem encodedNodup {V : Type u} (label : V → Int)
    (injective : Function.Injective label) (nodes : List V)
    (unique : nodes.Nodup) : (encodeNodes label nodes).Nodup := by
  induction nodes with
  | nil => simp [encodeNodes]
  | cons node rest ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    simp only [encodeNodes,List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail⟩
    intro member
    obtain ⟨other,member,same⟩ := List.mem_map.mp member
    have equal := injective (Value.integer.inj same)
    exact absent (by simpa only [equal] using member)

theorem sourceRedSeqRegistration_constructedGraphHierarchy {V : Type u}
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
      (∀ node, tree.parent node = none ↔ node = none) := by
  obtain ⟨childLayout,parents,children,semanticParents,labelSame,treeSame,dictionarySame,
    childMemory,parentField,parentOwner,parentReads,nilOnlyRoot,incidence,unique⟩ :=
    sourceRedSeqRegistration_virtualRowMemory live rootLabel virtualLabel injective
      covered init registration seed sourceArgument run
  let tree : HybridTree (Option V) := ⟨semanticParents,children⟩
  obtain ⟨sourcedLive,sourcedRegistry,_,_,_,_⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have storage := (sourceWholeRebuild_nativeStorageFields sourcedLive sourcedRegistry run).1
  obtain ⟨nilParents,nilField,nilOwner,nilTyped,nilRead⟩ :=
    sourceRedSeqRegistration_wholeRebuildVirtualRootParentRead live rootLabel virtualLabel injective
      covered init registration seed sourceArgument run
  have same : nilParents = parents := Value.reference.inj (Option.some.inj (nilField.symm.trans parentField))
  have parentTyped : ∃ entries order, after.heap parents = some (.dictionary entries order) := by
    simpa only [same] using nilTyped
  have levelTyped : LevelDictionaryTyped after.heap (.reference treeLayout.tree) := by
    have absent : readAttribute after.heap (.reference treeLayout.tree) "level" = none := by
      cases run with
      | rebuild setup seedRun loop returnTuple =>
        have constructedStorage := sourceRebuildSetupSeed_maintained sourcedLive sourcedRegistry setup seedRun
        have history := sourceRebuildWhile_history constructedStorage loop
        obtain ⟨order,attributes⟩ := sourceBackendSeed_attributes seedRun
        have looped := (maintainedHistory_attributeFrame attributes history).trans attributes
        have finalAttributes := (allocateOwned_existingObjects returnTuple _ _ looped).trans looped
        simp [readAttribute,finalAttributes,constructorAttributes,attributePut]
    intro receiver read
    rw [absent] at read
    cases read
  have consistency : EncodedChildConsistency childLayout tree.parent (encodedChildren childLayout tree.children) := by
    intro source target member
    obtain ⟨node,member,same⟩ := List.mem_map.mp member
    have equal : node = target := injective (Value.integer.inj (by simpa only [labelSame] using same))
    exact (incidence source target (by simpa only [equal] using member)).2
  have encodedUnique : UniqueChildLists (encodedChildren childLayout tree.children) := by
    intro node
    exact encodedNodup _ childLayout.label_injective _ (unique node)
  have hierarchy : HierarchyMemory after childLayout parents tree :=
    ⟨by
        change ChildMemory after.owners after.heap childLayout (fun node => encodeNodes childLayout.label (children node))
        rw [labelSame]
        exact childMemory,
      by simpa only [treeSame] using parentField,
      by simpa only [labelSame,tree] using parentReads,parentOwner⟩
  have result : GraphHierarchy after childLayout parents none tree :=
    ⟨hierarchy,parentTyped,consistency,encodedUnique,(nilOnlyRoot none).mpr rfl,
      by simpa only [treeSame] using levelTyped,
      by simpa only [treeSame] using storage.core.fields.fields "root_succ" .rootChildren (by decide),
      by simpa only [treeSame] using storage.core.fields.fields "level" .levelDictionary (by decide)⟩
  exact ⟨childLayout,parents,tree,labelSame,treeSame,dictionarySame,result,nilOnlyRoot⟩

end LNF.Reducible.DfsD3
