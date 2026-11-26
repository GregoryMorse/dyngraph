module

public import LNF.Reducible.SourceWholeRebuildNativeRows
import LNF.Reducible.SourceRootListNodeMemory

public section

/-! Child-list contents remain real-node labels through actual descent.
The BEFORE invariant and real yielded child still need whole-run provenance. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def SourceRebuildChildPayloadLabelDomain (state : OwnedHeap) (label : N → Int) (root : N) : Prop :=
  ∀ address node, state.owners address = some (.childList node) →
    ∃ values, state.heap address = some (.array values) ∧ RealNodeValues label root values

theorem sourceRebuildChildPayloadLabelDomain_decoded {state : OwnedHeap} {label : N → Int} {root : N}
    (domain : SourceRebuildChildPayloadLabelDomain state label root) :
    ∀ address node, state.owners address = some (.childList node) →
      ∃ nodes : List N, state.heap address = some (.array (encodeNodes label nodes)) ∧ ∀ n ∈ nodes, n ≠ root := by
  intro address node owned
  obtain ⟨values,typed,real⟩ := domain address node owned
  obtain ⟨nodes,encoded,real⟩ := realNodeValues_decoded real
  exact ⟨nodes,by simpa only [encoded] using typed,real⟩

theorem sourceRebuildChildPayloadLabelDomain_allocate {before after : OwnedHeap} {label : N → Int} {root : N}
    {address : Nat} {role : StorageRole} {object : Object}
    (domain : SourceRebuildChildPayloadLabelDomain before label root)
    (newCell : ∀ node, role = .childList node → object = .array [])
    (run : allocateOwned before address role object = some after) :
    SourceRebuildChildPayloadLabelDomain after label root := by
  obtain ⟨heap,owners⟩ := allocateOwned_result run
  intro location node owned
  by_cases same : location = address
  · subst location
    have roleEqual : role = .childList node := by simpa [owners] using owned
    exact ⟨[],by simp [heap,newCell node roleEqual,replaceObject],by intro value member; cases member⟩
  · have old : before.owners location = some (.childList node) := by simpa only [owners,if_neg same] using owned
    obtain ⟨values,typed,real⟩ := domain location node old
    exact ⟨values,(by simpa only [heap,replaceObject,if_neg same] using typed),real⟩

theorem sourceRebuildChildPayloadLabelDomain_dictionaryWrite {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root : N} {receiver value : Value} {key : Int}
    (domain : SourceRebuildChildPayloadLabelDomain before label root)
    (run : dictionaryWrite before.heap receiver key value = some after) :
    SourceRebuildChildPayloadLabelDomain ⟨after,before.owners⟩ label root := by
  intro address node owned
  obtain ⟨values,typed,real⟩ := domain address node owned
  exact ⟨values,(dictionaryWrite_array_frame typed run).trans typed,real⟩

theorem sourceRebuildChildPayloadLabelDomain_append {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root child : N} {receiver : Value}
    (domain : SourceRebuildChildPayloadLabelDomain before label root) (real : child ≠ root)
    (run : arrayAppend before.heap receiver (.integer (label child)) = some after) :
    SourceRebuildChildPayloadLabelDomain ⟨after,before.owners⟩ label root := by
  cases receiver <;> simp [arrayAppend] at run
  rename_i target
  intro address node owned
  obtain ⟨values,typed,contents⟩ := domain address node owned
  by_cases same : address = target
  · subst address
    have effect := arrayAppend_result typed run
    exact ⟨values ++ [.integer (label child)],by simp [effect,replaceObject],realNodeValues_appendNode contents real⟩
  · cases targetRead : before.heap target <;> simp [targetRead] at run
    rename_i object
    cases object <;> simp at run
    cases run
    exact ⟨values,(replaceObject_other _ _ _ _ same).trans typed,contents⟩

theorem sourceRebuildChildPayloadLabelDomain_remove {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root : N} {receiver removed : Value}
    (domain : SourceRebuildChildPayloadLabelDomain before label root)
    (run : arrayRemove before.heap receiver removed = some after) :
    SourceRebuildChildPayloadLabelDomain ⟨after,before.owners⟩ label root := by
  cases receiver <;> simp [arrayRemove] at run
  rename_i target
  intro address node owned
  obtain ⟨values,typed,contents⟩ := domain address node owned
  by_cases same : address = target
  · subst address
    have effect := arrayRemove_result typed run
    exact ⟨values.erase removed,by simp [effect,replaceObject],realNodeValues_erase contents⟩
  · cases targetRead : before.heap target <;> simp [targetRead] at run
    rename_i object
    cases object <;> simp at run
    rcases run with ⟨_,rfl⟩
    exact ⟨values,(replaceObject_other _ _ _ _ same).trans typed,contents⟩

theorem sourceTreeAddNode_childPayloadLabelDomain {before after : OwnedHeap} {label : N → Int} {root child : N}
    {tree children cell : Nat}
    (domain : SourceRebuildChildPayloadLabelDomain before label root) (real : child ≠ root)
    (run : SourceDefaultTreeAddNodeRun tree children (label child) cell before after) :
    SourceRebuildChildPayloadLabelDomain after label root := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap virtual appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have allocatedDomain := sourceRebuildChildPayloadLabelDomain_allocate domain (by intro node equal; rfl) allocate
    have assigned := sourceRebuildChildPayloadLabelDomain_dictionaryWrite allocatedDomain childAssign
    have parented := sourceRebuildChildPayloadLabelDomain_dictionaryWrite assigned parentAssign
    exact sourceRebuildChildPayloadLabelDomain_append (before := ⟨parentHeap,allocated.owners⟩) parented real append

theorem sourceTreeAddEdge_childPayloadLabelDomain {before : OwnedHeap} {after : Heap} {label : N → Int} {root child : N}
    {tree : Nat} {parent virtual : Int}
    (domain : SourceRebuildChildPayloadLabelDomain before label root) (real : child ≠ root)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree parent (label child) virtual after) :
    SourceRebuildChildPayloadLabelDomain ⟨after,before.owners⟩ label root := by
  cases run with
  | virtualReturn header virtual rootRead append => exact sourceRebuildChildPayloadLabelDomain_append domain real append
  | realReturn different body depthFalse checkFalse =>
    cases body with
    | virtualAppend header virtual rootRead append => exact sourceRebuildChildPayloadLabelDomain_append domain real append
    | @real successorDictionary rootChildren currentChildren dictionary h1 h2 afterHeap header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
      have erased := sourceRebuildChildPayloadLabelDomain_remove domain erase
      have appended := sourceRebuildChildPayloadLabelDomain_append erased real append
      exact sourceRebuildChildPayloadLabelDomain_dictionaryWrite (before := ⟨h2,before.owners⟩) appended assign

theorem sourceRebuildTuplePush_childPayloadLabelDomain {before after : OwnedHeap} {label : N → Int} {root : N}
    {stack : Nat} {node : Int} {pre : Value}
    (domain : SourceRebuildChildPayloadLabelDomain before label root)
    (stackOwned : before.owners stack = some (.privateStorage 2))
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    SourceRebuildChildPayloadLabelDomain after label root := by
  cases run with
  | @push allocated afterHeap tuple allocate append =>
    have allocatedDomain := sourceRebuildChildPayloadLabelDomain_allocate domain (by intro node equal; cases equal) allocate
    obtain ⟨heap,owners⟩ := allocateOwned_result allocate
    intro address child owned
    have separate : address ≠ stack := by
      intro same
      subst address
      by_cases fresh : stack = tuple
      · simpa [owners,fresh] using owned
      · have old : before.owners stack = some (.childList child) := by simpa [owners,fresh] using owned
        rw [stackOwned] at old
        cases old
    obtain ⟨values,typed,contents⟩ := allocatedDomain address child owned
    cases stackRead : allocated.heap stack <;> simp [arrayAppend,stackRead] at append
    rename_i object
    cases object <;> simp at append
    cases append
    exact ⟨values,(replaceObject_other _ _ _ _ separate).trans typed,contents⟩

private theorem nodeAdd_existingOwner {before after : OwnedHeap} {tree children cell address : Nat} {node : Int} {role : StorageRole}
    (live : StorageLive before) (owned : before.owners address = some role)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) : after.owners address = some role := by
  cases run with
  | add allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    exact (allocateOwned_old_frame live owned allocate).2.trans owned

private theorem tuplePush_existingOwner {before after : OwnedHeap} {stack address : Nat} {node : Int} {pre : Value} {role : StorageRole}
    (live : StorageLive before) (owned : before.owners address = some role)
    (run : SourceRebuildTuplePushRun stack node pre before after) : after.owners address = some role := by
  cases run with
  | push allocate append => exact (allocateOwned_old_frame live owned allocate).2.trans owned

theorem sourceRebuildDescend_childPayloadLabelDomain {before after : OwnedHeap} {label : N → Int} {root child : N}
    {tree children intervals reverse graph stack : Nat} {parent : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildChildPayloadLabelDomain before label root) (real : child ≠ root)
    (stackOwned : before.owners stack = some (.privateStorage 2))
    (run : SourceRebuildDescendRun tree children stack parent (label child) pre before after) :
    SourceRebuildChildPayloadLabelDomain after label root := by
  cases run with
  | @descend nodeAdded parentPushed finalState edgeHeap childCell virtual treeNode treeEdge parentPush childPush =>
    have nodeDomain := sourceTreeAddNode_childPayloadLabelDomain domain real treeNode
    have edgeDomain := sourceTreeAddEdge_childPayloadLabelDomain nodeDomain real treeEdge
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have nodeStack := nodeAdd_existingOwner storage.core.live stackOwned treeNode
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage treeEdge
    have parentDomain := sourceRebuildTuplePush_childPayloadLabelDomain edgeDomain nodeStack parentPush
    have parentOwned := tuplePush_existingOwner edgeStorage.core.live nodeStack parentPush
    exact sourceRebuildTuplePush_childPayloadLabelDomain parentDomain parentOwned childPush

end LNF.Reducible.DfsD3
