module

public import LNF.Reducible.SourceDeletionLoopVcSubset

public section

/-! Actual LCA label provenance from current semantic parent reads. A normal
    seek cannot continue at None: membership/root guards and subscript fail.
    No desired returned label or nil-only-root certificate is required. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem heapTreeLcaSeekRun_none_invalid {heap : Heap} {tree : Value} {label : N → Int}
    {path : List N} {root : N} {result : Value}
    (rootRead : readAttribute heap tree "virtual_root" = some (.integer (label root)))
    (run : HeapTreeLcaSeekRun heap tree (encodeNodes label path) .none result) : False := by
  cases run with
  | member current inside =>
    obtain ⟨node,member,equal⟩ := List.mem_map.mp inside
    cases equal
  | root current outside field => rw [rootRead] at field; cases field
  | step outside currentRoot nonRoot field read rest =>
    cases dictionary : readAttribute heap tree "pred" <;> rw [dictionary] at field
    · cases field
    · rename_i receiver
      have same : receiver = _ := Option.some.inj field
      subst receiver
      rename_i dictionaryValue
      cases dictionaryValue <;> simp [readSubscript] at read

theorem heapTreeLcaSeekRun_encoded {parent : N → Option N} {heap : Heap}
    (memory : TreeParentMemory parent heap) {root : N}
    (rootRead : readAttribute heap memory.tree "virtual_root" = some (.integer (memory.label root)))
    {path : List N} {node : N} {result : Value}
    (run : HeapTreeLcaSeekRun heap memory.tree (encodeNodes memory.label path) (.integer (memory.label node)) result) :
    ∃ finish, result = .integer (memory.label finish) ∧ TreeLcaSeekRun parent root path node finish := by
  have general : ∀ value result, HeapTreeLcaSeekRun heap memory.tree (encodeNodes memory.label path) value result →
      ∀ node, value = .integer (memory.label node) →
        ∃ finish, result = .integer (memory.label finish) ∧ TreeLcaSeekRun parent root path node finish := by
    intro value result execution
    induction execution with
    | member current inside =>
      intro node same
      refine ⟨node,same,.stop node (Or.inl ?_)⟩
      rw [same] at inside
      exact (encodeNodes_member _ memory.label_injective _ _).mp inside
    | root current outside field =>
      intro node same
      have rootEqual : node = root := memory.label_injective (Value.integer.inj (Option.some.inj ((same ▸ field).symm.trans rootRead)))
      exact ⟨node,same,.stop node (Or.inr rootEqual)⟩
    | @step current virtualRoot dictionary next result outside currentRoot nonRoot field read rest ih =>
      intro node same
      have rootEqual := Option.some.inj (currentRoot.symm.trans rootRead)
      have real : node ≠ root := by intro equal; exact nonRoot (by simp [same,rootEqual,equal])
      have dictionaryEqual := Option.some.inj (field.symm.trans memory.attributeRead)
      subst dictionary
      have nextEqual : next = sourceNodeValue memory.label (parent node) := by
        rw [same] at read
        exact Option.some.inj (read.symm.trans (memory.reads node))
      cases parentRead : parent node with
      | none =>
        have nil : next = .none := by simpa [parentRead,sourceNodeValue] using nextEqual
        exact False.elim (heapTreeLcaSeekRun_none_invalid rootRead (by simpa only [nil] using rest))
      | some previous =>
        have labelled : next = .integer (memory.label previous) := by simpa [parentRead,sourceNodeValue] using nextEqual
        obtain ⟨finish,resultEqual,abstract⟩ := ih previous labelled
        refine ⟨finish,resultEqual,.step ?_ real parentRead abstract⟩
        intro member
        exact outside (by rw [same]; exact (encodeNodes_member _ memory.label_injective _ _).mpr member)
  exact general _ _ run node rfl

theorem heapTreeLcaRun_encoded {parent : N → Option N} {heap : Heap}
    (memory : TreeParentMemory parent heap) {root : N}
    (rootRead : readAttribute heap memory.tree "virtual_root" = some (.integer (memory.label root)))
    (source target : N) {result : Value}
    (run : HeapTreeLcaRun heap memory.tree (.integer (memory.label source)) (.integer (memory.label target)) result) :
    ∃ path finish, result = .integer (memory.label finish) ∧
      TreeLcaCollectRun parent (some target) [] path ∧ TreeLcaSeekRun parent root path source finish := by
  cases run with
  | execute collect seek =>
    obtain ⟨path,encoded,abstractCollect⟩ := heapTreeLcaCollectRun_parent memory (node := some target) (before := [])
      (by simpa [sourceNodeValue,encodeNodes] using collect)
    rw [encoded] at seek
    obtain ⟨finish,resultEqual,abstractSeek⟩ := heapTreeLcaSeekRun_encoded memory rootRead seek
    exact ⟨path,finish,resultEqual,abstractCollect,abstractSeek⟩

def graphHierarchy_parentMemory {state : OwnedHeap} {layout : ChildLayout N} {parents : Nat}
    {root : N} {tree : HybridTree N} (memory : GraphHierarchy state layout parents root tree) :
    TreeParentMemory tree.parent state.heap :=
  ⟨layout.label,layout.label_injective,.reference layout.tree,.reference parents,memory.hierarchy.parentField,memory.hierarchy.parentReads⟩

theorem graphHierarchy_lcaDecoded {state : OwnedHeap} {layout : ChildLayout N} {parents : Nat}
    {root source target : N} {tree : HybridTree N} {raw : Int}
    (memory : GraphHierarchy state layout parents root tree)
    (rootRead : readAttribute state.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (run : HeapTreeLcaRun state.heap (.reference layout.tree) (.integer (layout.label source)) (.integer (layout.label target)) (.integer raw)) :
    ∃ path finish, layout.label finish = raw ∧
      TreeLcaCollectRun tree.parent (some target) [] path ∧ TreeLcaSeekRun tree.parent root path source finish := by
  obtain ⟨path,finish,labelled,collect,seek⟩ := heapTreeLcaRun_encoded (graphHierarchy_parentMemory memory) rootRead source target run
  exact ⟨path,finish,(Value.integer.inj labelled).symm,collect,seek⟩

end LNF.Reducible.DfsD3
