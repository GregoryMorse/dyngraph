module

public import LNF.Reducible.SourceRebuildPreparedChildPayloads
import LNF.Reducible.SourceRootListNodeMemory

public section

/-! Rebuild payloads are scoped to cells fresh relative to the starting heap.
Old unrelated child cells impose no hypothesis on the caller. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u} {baseline : Heap}

@[expose] def SourceRebuildScopedChildPayloadLabelDomain (baseline : Heap) (state : OwnedHeap) (label : N → Int) (root : N) : Prop :=
  ∀ address node, baseline address = none → state.owners address = some (.childList node) →
    ∃ values, state.heap address = some (.array values) ∧ RealNodeValues label root values

theorem sourceRebuildScopedChildPayloadLabelDomain_decoded {state : OwnedHeap} {label : N → Int} {root : N}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline state label root) :
    ∀ address node, baseline address = none → state.owners address = some (.childList node) →
      ∃ nodes : List N, state.heap address = some (.array (encodeNodes label nodes)) ∧ ∀ n ∈ nodes, n ≠ root := by
  intro address node fresh owned
  obtain ⟨values,typed,real⟩ := domain address node fresh owned
  obtain ⟨nodes,encoded,real⟩ := realNodeValues_decoded real
  exact ⟨nodes,by simpa only [encoded] using typed,real⟩

theorem sourceRebuildScopedChildPayloadLabelDomain_allocate {before after : OwnedHeap} {label : N → Int} {root : N}
    {address : Nat} {role : StorageRole} {object : Object}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (newCell : ∀ node, role = .childList node → object = .array [])
    (run : allocateOwned before address role object = some after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after label root := by
  obtain ⟨heap,owners⟩ := allocateOwned_result run
  intro location node fresh owned
  by_cases same : location = address
  · subst location
    have roleEqual : role = .childList node := by simpa [owners] using owned
    exact ⟨[],by simp [heap,newCell node roleEqual,replaceObject],by intro value member; cases member⟩
  · have old : before.owners location = some (.childList node) := by simpa only [owners,if_neg same] using owned
    obtain ⟨values,typed,real⟩ := domain location node fresh old
    exact ⟨values,(by simpa only [heap,replaceObject,if_neg same] using typed),real⟩

theorem sourceRebuildScopedChildPayloadLabelDomain_dictionaryWrite {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root : N} {receiver value : Value} {key : Int}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (run : dictionaryWrite before.heap receiver key value = some after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline ⟨after,before.owners⟩ label root := by
  intro address node fresh owned
  obtain ⟨values,typed,real⟩ := domain address node fresh owned
  exact ⟨values,(dictionaryWrite_array_frame typed run).trans typed,real⟩

theorem sourceRebuildScopedChildPayloadLabelDomain_append {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root child : N} {receiver : Value}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root) (real : child ≠ root)
    (run : arrayAppend before.heap receiver (.integer (label child)) = some after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline ⟨after,before.owners⟩ label root := by
  cases receiver <;> simp [arrayAppend] at run
  rename_i target
  intro address node fresh owned
  obtain ⟨values,typed,contents⟩ := domain address node fresh owned
  by_cases same : address = target
  · subst address
    have effect := arrayAppend_result typed run
    exact ⟨values ++ [.integer (label child)],by simp [effect,replaceObject],realNodeValues_appendNode contents real⟩
  · cases targetRead : before.heap target <;> simp [targetRead] at run
    rename_i object
    cases object <;> simp at run
    cases run
    exact ⟨values,(replaceObject_other _ _ _ _ same).trans typed,contents⟩

theorem sourceRebuildScopedChildPayloadLabelDomain_remove {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root : N} {receiver removed : Value}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (run : arrayRemove before.heap receiver removed = some after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline ⟨after,before.owners⟩ label root := by
  cases receiver <;> simp [arrayRemove] at run
  rename_i target
  intro address node fresh owned
  obtain ⟨values,typed,contents⟩ := domain address node fresh owned
  by_cases same : address = target
  · subst address
    have effect := arrayRemove_result typed run
    exact ⟨values.erase removed,by simp [effect,replaceObject],realNodeValues_erase contents⟩
  · cases targetRead : before.heap target <;> simp [targetRead] at run
    rename_i object
    cases object <;> simp at run
    rcases run with ⟨_,rfl⟩
    exact ⟨values,(replaceObject_other _ _ _ _ same).trans typed,contents⟩

theorem sourceTreeAddNode_scopedChildPayloadLabelDomain {before after : OwnedHeap} {label : N → Int} {root child : N}
    {tree children cell : Nat}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root) (real : child ≠ root)
    (run : SourceDefaultTreeAddNodeRun tree children (label child) cell before after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after label root := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap virtual appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have allocatedDomain := sourceRebuildScopedChildPayloadLabelDomain_allocate domain (by intro node equal; rfl) allocate
    have assigned := sourceRebuildScopedChildPayloadLabelDomain_dictionaryWrite allocatedDomain childAssign
    have parented := sourceRebuildScopedChildPayloadLabelDomain_dictionaryWrite assigned parentAssign
    exact sourceRebuildScopedChildPayloadLabelDomain_append (before := ⟨parentHeap,allocated.owners⟩) parented real append

theorem sourceTreeAddEdge_scopedChildPayloadLabelDomain {before : OwnedHeap} {after : Heap} {label : N → Int} {root child : N}
    {tree : Nat} {parent virtual : Int}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root) (real : child ≠ root)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree parent (label child) virtual after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline ⟨after,before.owners⟩ label root := by
  cases run with
  | virtualReturn header virtual rootRead append => exact sourceRebuildScopedChildPayloadLabelDomain_append domain real append
  | realReturn different body depthFalse checkFalse =>
    cases body with
    | virtualAppend header virtual rootRead append => exact sourceRebuildScopedChildPayloadLabelDomain_append domain real append
    | @real successorDictionary rootChildren currentChildren dictionary h1 h2 afterHeap header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
      have erased := sourceRebuildScopedChildPayloadLabelDomain_remove domain erase
      have appended := sourceRebuildScopedChildPayloadLabelDomain_append erased real append
      exact sourceRebuildScopedChildPayloadLabelDomain_dictionaryWrite (before := ⟨h2,before.owners⟩) appended assign

theorem sourceRebuildTuplePush_scopedChildPayloadLabelDomain {before after : OwnedHeap} {label : N → Int} {root : N}
    {stack : Nat} {node : Int} {pre : Value}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (stackOwned : before.owners stack = some (.privateStorage 2))
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after label root := by
  cases run with
  | @push allocated afterHeap tuple allocate append =>
    have allocatedDomain := sourceRebuildScopedChildPayloadLabelDomain_allocate domain (by intro node equal; cases equal) allocate
    obtain ⟨heap,owners⟩ := allocateOwned_result allocate
    intro address child fresh owned
    have separate : address ≠ stack := by
      intro same
      subst address
      by_cases fresh : stack = tuple
      · simpa [owners,fresh] using owned
      · have old : before.owners stack = some (.childList child) := by simpa [owners,fresh] using owned
        rw [stackOwned] at old
        cases old
    obtain ⟨values,typed,contents⟩ := allocatedDomain address child fresh owned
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

theorem sourceRebuildDescend_scopedChildPayloadLabelDomain {before after : OwnedHeap} {label : N → Int} {root child : N}
    {tree children intervals reverse graph stack : Nat} {parent : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root) (real : child ≠ root)
    (stackOwned : before.owners stack = some (.privateStorage 2))
    (run : SourceRebuildDescendRun tree children stack parent (label child) pre before after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after label root := by
  cases run with
  | @descend nodeAdded parentPushed finalState edgeHeap childCell virtual treeNode treeEdge parentPush childPush =>
    have nodeDomain := sourceTreeAddNode_scopedChildPayloadLabelDomain domain real treeNode
    have edgeDomain := sourceTreeAddEdge_scopedChildPayloadLabelDomain nodeDomain real treeEdge
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have nodeStack := nodeAdd_existingOwner storage.core.live stackOwned treeNode
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage treeEdge
    have parentDomain := sourceRebuildTuplePush_scopedChildPayloadLabelDomain edgeDomain nodeStack parentPush
    have parentOwned := tuplePush_existingOwner edgeStorage.core.live nodeStack parentPush
    exact sourceRebuildTuplePush_scopedChildPayloadLabelDomain parentDomain parentOwned childPush

private theorem domain_heapFrame {before : OwnedHeap} {after : Heap} {label : N → Int} {root : N}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (frame : ∀ address node, before.owners address = some (.childList node) → after address = before.heap address) :
    SourceRebuildScopedChildPayloadLabelDomain baseline ⟨after,before.owners⟩ label root := by
  intro address node fresh owned
  obtain ⟨values,typed,real⟩ := domain address node fresh owned
  exact ⟨values,(frame address node owned).trans typed,real⟩

theorem sourceRebuildVisitedInsert_scopedChildPayloadLabelDomain {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root : N} {receiver value : Value}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (run : visitedInsert before.heap receiver value = some after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline ⟨after,before.owners⟩ label root := by
  rcases rebuildVisitedInsert_primitive run with same | mutation
  · simpa only [same] using domain
  · intro address node fresh owned
    obtain ⟨values,typed,real⟩ := domain address node fresh owned
    cases mutation with
    | @change target old next actual =>
      have different : address ≠ target := by intro same; rw [same,actual] at typed; cases typed
      exact ⟨values,(replaceObject_other _ _ _ _ different).trans typed,real⟩

theorem sourceRebuildIntervalStore_scopedChildPayloadLabelDomain {before after : OwnedHeap}
    {label : N → Int} {root : N} {dictionary : Value} {node : Int} {cell : Nat} {values : List Value}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (run : OwnedArrayStoreRun before dictionary node cell (.intervalList node) values after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after label root := by
  cases run with
  | store allocate assign =>
    have allocated := sourceRebuildScopedChildPayloadLabelDomain_allocate domain (by intro node equal; cases equal) allocate
    exact sourceRebuildScopedChildPayloadLabelDomain_dictionaryWrite allocated assign

theorem sourceRebuildEnterClock_scopedChildPayloadLabelDomain {before after : OwnedHeap}
    {label : N → Int} {root : N} {intervals reverse visited : Nat} {node time : Int}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after label root := by
  cases run with
  | @enter visitedHeap afterHeap intervalled cell visit interval reverseWrite =>
    have visitedDomain := sourceRebuildVisitedInsert_scopedChildPayloadLabelDomain domain visit
    have intervalDomain := sourceRebuildIntervalStore_scopedChildPayloadLabelDomain visitedDomain interval
    exact sourceRebuildScopedChildPayloadLabelDomain_dictionaryWrite (before := intervalled) intervalDomain reverseWrite

theorem sourceRebuildPrepare_scopedChildPayloadLabelDomain {before after : OwnedHeap}
    {label : N → Int} {root : N} {intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre before prepared nextTime after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after label root := by
  cases run with
  | fresh pending clock iterator =>
    have entered := sourceRebuildEnterClock_scopedChildPayloadLabelDomain domain clock
    cases iterator with
    | native mode source allocate =>
      exact sourceRebuildScopedChildPayloadLabelDomain_allocate entered (by intro node equal; cases equal) allocate
    | sorted mode source keys enumeration allocate =>
      exact sourceRebuildScopedChildPayloadLabelDomain_allocate entered (by intro node equal; cases equal) allocate
  | resume initialized => exact domain

theorem sourceRebuildForeignArraySet_scopedChildPayloadLabelDomain {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root : N} {address index : Nat} {value : Value} {role : StorageRole}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (owned : before.owners address = some role) (foreign : role.isTree = false)
    (run : arraySet before.heap (.reference address) index value = some after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline ⟨after,before.owners⟩ label root := by
  exact domain_heapFrame domain (fun cell node owner => arraySet_foreign_frame owned foreign run cell _ owner rfl)

theorem sourceRebuildNext_scopedChildPayloadLabelDomain {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root : N} {order : Option Nat} {pre : Value} {index : Nat} {next : Option Int}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (cursor : ∃ address, pre = .reference address ∧ before.owners address = some (.privateStorage 11))
    (run : SourceRebuildNextRun order pre index before.heap next after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline ⟨after,before.owners⟩ label root := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    obtain ⟨address,reference,owned⟩ := cursor
    rw [reference] at advance
    exact sourceRebuildForeignArraySet_scopedChildPayloadLabelDomain domain owned rfl advance
  | nativeDone => exact domain
  | sortedYield => exact domain
  | sortedDone => exact domain

theorem sourceRebuildExitClock_scopedChildPayloadLabelDomain {before after : OwnedHeap}
    {label : N → Int} {root : N} {tree children intervals reverse graph : Nat} {node time : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (run : SourceRebuildExitClockRun intervals reverse node time before after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after label root := by
  obtain ⟨clock⟩ := storage.core.clock
  cases run with
  | @exit slotted afterHeap cell lookup slot reverseWrite =>
    obtain ⟨address,reference,owned⟩ := clock.cellsOwned _ _ lookup
    rw [reference] at slot
    have slottedDomain := sourceRebuildForeignArraySet_scopedChildPayloadLabelDomain domain owned rfl slot
    exact sourceRebuildScopedChildPayloadLabelDomain_dictionaryWrite (before := ⟨slotted,before.owners⟩) slottedDomain reverseWrite

theorem sourceRebuildPop_scopedChildPayloadLabelDomain {before : OwnedHeap} {after : Heap}
    {label : N → Int} {root : N} {stack : Nat} {value : Value}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (owned : before.owners stack = some (.privateStorage 2))
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) :
    SourceRebuildScopedChildPayloadLabelDomain baseline ⟨after,before.owners⟩ label root := by
  have actual := run
  cases typed : before.heap stack <;> simp [arrayPopLast,typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i values
  cases reversed : values.reverse <;> simp [reversed] at run
  rename_i head tail
  obtain ⟨rfl,rfl⟩ := run
  have frame := replaceOwned_roleFrame (heap := before.heap) (.array tail.reverse) owned
  exact domain_heapFrame domain (fun address node owner => frame address _ owner (by simp))

theorem sourceRebuildScopedChildPayloadLabelDomain_initial {state : OwnedHeap} {label : N → Int} {root : N}
    (live : StorageLive state) : SourceRebuildScopedChildPayloadLabelDomain state.heap state label root := by
  intro address node fresh owned
  obtain ⟨object,typed⟩ := live address _ owned
  rw [fresh] at typed
  cases typed

theorem sourceRebuildAttributeAssign_scopedChildPayloadLabelDomain {before after : OwnedHeap}
    {label : N → Int} {root : N} {tree : Nat} {name : String} {value : Value}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (run : ownedTreeAttributeAssign before tree name value = some after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after label root := by
  have owners := ownedTreeAttributeAssign_owners run
  have actual := ownedTreeAttributeAssign_heapRun run
  intro address node fresh owned
  rw [owners] at owned
  obtain ⟨values,typed,real⟩ := domain address node fresh owned
  cases treeRead : before.heap tree <;> simp [treeAttributeAssign,treeRead] at actual
  rename_i object
  cases object <;> simp at actual
  have effect := actual.symm
  have different : address ≠ tree := by intro same; rw [same,treeRead] at typed; cases typed
  exact ⟨values,by simpa only [effect,replaceObject,if_neg different] using typed,real⟩

theorem sourceTreeConstructor_scopedChildPayloadLabelDomain {before after : OwnedHeap}
    {label : N → Int} {root : N} {layout : TreeConstructorLayout} {nativeRoot : Int} {check depth : Bool}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (run : SourceTreeConstructorRun layout nativeRoot check depth before after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after label root := by
  cases run with
  | @create self rooted children parented succeeded predicated leveled checked flagged listed finalState allocateSelf virtualRoot childRhs parentRhs successorField parentField level checkField depthField rootList rootField =>
    have selfDomain := sourceRebuildScopedChildPayloadLabelDomain_allocate domain (by intro node equal; cases equal) allocateSelf
    have rootedDomain := sourceRebuildAttributeAssign_scopedChildPayloadLabelDomain selfDomain virtualRoot
    have childrenDomain : SourceRebuildScopedChildPayloadLabelDomain baseline children label root := by
      cases childRhs with
      | create list dict =>
        have cellDomain := sourceRebuildScopedChildPayloadLabelDomain_allocate rootedDomain (by intro node equal; rfl) list
        exact sourceRebuildScopedChildPayloadLabelDomain_allocate cellDomain (by intro node equal; cases equal) dict
    have parentedDomain := sourceRebuildScopedChildPayloadLabelDomain_allocate childrenDomain (by intro node equal; cases equal) parentRhs
    have succeededDomain := sourceRebuildAttributeAssign_scopedChildPayloadLabelDomain parentedDomain successorField
    have predicatedDomain := sourceRebuildAttributeAssign_scopedChildPayloadLabelDomain succeededDomain parentField
    have leveledDomain : SourceRebuildScopedChildPayloadLabelDomain baseline leveled label root := by
      cases level with
      | disabled => exact predicatedDomain
      | enabled allocate assign =>
        have allocatedDomain := sourceRebuildScopedChildPayloadLabelDomain_allocate predicatedDomain (by intro node equal; cases equal) allocate
        exact sourceRebuildAttributeAssign_scopedChildPayloadLabelDomain allocatedDomain assign
    have checkedDomain := sourceRebuildAttributeAssign_scopedChildPayloadLabelDomain leveledDomain checkField
    have flaggedDomain := sourceRebuildAttributeAssign_scopedChildPayloadLabelDomain checkedDomain depthField
    have listedDomain := sourceRebuildScopedChildPayloadLabelDomain_allocate flaggedDomain (by intro node equal; cases equal) rootList
    exact sourceRebuildAttributeAssign_scopedChildPayloadLabelDomain listedDomain rootField

theorem sourceRebuildScopedChildPayloadLabelDomain_seed {before after : OwnedHeap}
    {label : N → Int} {root : N} {layout : TreeConstructorLayout} {nativeRoot : Int}
    {check depth : Bool} {intervals reverse : Nat}
    (live : StorageLive before)
    (run : SourceBackendSeedRun layout nativeRoot check depth intervals reverse before after) :
    SourceRebuildScopedChildPayloadLabelDomain before.heap after label root := by
  cases run with
  | seed tree clock =>
    have treeDomain := sourceTreeConstructor_scopedChildPayloadLabelDomain
      (sourceRebuildScopedChildPayloadLabelDomain_initial (label := label) (root := root) live) tree
    cases clock with
    | dictionaries interval reverse =>
      have intervalDomain := sourceRebuildScopedChildPayloadLabelDomain_allocate treeDomain (by intro node equal; cases equal) interval
      exact sourceRebuildScopedChildPayloadLabelDomain_allocate intervalDomain (by intro node equal; cases equal) reverse

end LNF.Reducible.DfsD3
