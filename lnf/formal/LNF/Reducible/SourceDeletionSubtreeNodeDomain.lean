module

public import LNF.Reducible.SourceDeletionNodeDomain

public section

/-! The literal finite subtree traversal generates a real-node vc domain.
    Coverage, termination and exact DFS region remain separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem privateAddress_notTree {state : OwnedHeap} {privateAddress address : Nat}
    {role : StorageRole} {token : Nat}
    (privateOwned : state.owners privateAddress = some (.privateStorage token))
    (owned : state.owners address = some role) (tree : role.isTree = true) : address ≠ privateAddress := by
  apply storage_roles_separate state.owners _ _ _ _ owned privateOwned
  intro same
  rw [same] at tree
  cases tree

theorem arrayPopLast_realNodeValues {heap after : Heap} {visit : Nat} {label : N → Int} {root : N}
    {values : List Value} {raw : Int} (typed : heap visit = some (.array values))
    (domain : RealNodeValues label root values)
    (run : arrayPopLast heap (.reference visit) = some (.integer raw,after)) :
    (∃ node : N, raw = label node ∧ node ≠ root) ∧
      ∃ remaining, after visit = some (.array remaining) ∧ RealNodeValues label root remaining := by
  cases reversed : values.reverse with
  | nil => simp [arrayPopLast,typed,reversed] at run
  | cons value rest =>
    have result : value = .integer raw ∧ replaceObject heap visit (.array rest.reverse) = after := by
      simpa [arrayPopLast,typed,reversed] using run
    have member : value ∈ values := by
      apply List.mem_reverse.mp
      rw [reversed]
      simp
    obtain ⟨node,labelled,real⟩ := domain value member
    refine ⟨⟨node,Value.integer.inj (result.1.symm.trans labelled),real⟩,rest.reverse,?_,?_⟩
    · rw [← result.2]; simp [replaceObject]
    · intro current belongs
      apply domain current
      apply List.mem_reverse.mp
      rw [reversed]
      exact List.mem_cons_of_mem value (List.mem_reverse.mp belongs)

theorem sourceDeletionSubtreeLoop_realNodeValues {before after : OwnedHeap} {layout : ChildLayout N}
    {parents visit vc : Nat} {root : N} {tree : HybridTree N} {visits members : List Value}
    (memory : GraphHierarchy before layout parents root tree)
    (visitOwned : before.owners visit = some (.privateStorage 23))
    (vcOwned : before.owners vc = some (.privateStorage 24))
    (visitTyped : before.heap visit = some (.array visits)) (visitDomain : RealNodeValues layout.label root visits)
    (vcTyped : before.heap vc = some (.set members)) (vcDomain : RealNodeValues layout.label root members)
    (run : SourceDeletionSubtreeLoopRun layout.tree visit vc before after) :
    ∃ values, after.heap vc = some (.set values) ∧ RealNodeValues layout.label root values := by
  induction run generalizing visits members with
  | done => exact ⟨members,vcTyped,vcDomain⟩
  | @step before after popped added extended raw dictionary array values pop add field lookup typed extend tail ih =>
    have distinct : vc ≠ visit := storage_roles_separate before.owners _ _ _ _ vcOwned visitOwned (by decide)
    obtain ⟨⟨node,labelled,real⟩,remaining,poppedVisit,remainingDomain⟩ := arrayPopLast_realNodeValues visitTyped visitDomain pop
    have popFrame : OwnedTreeFrame before ⟨popped,before.owners⟩ := fun address role owned isTree =>
      ⟨callerArrayPop_addressFrame (privateAddress_notTree visitOwned owned isTree) pop,rfl⟩
    have poppedMemory := graphHierarchy_afterOwnedTreeFrame memory popFrame
    have poppedVc := (callerArrayPop_addressFrame distinct pop).trans vcTyped
    obtain ⟨next,nextTyped,nextDomain⟩ := sourceNativeGraphSetRun_realNodeValues poppedVc vcDomain (fun _ => ⟨node,labelled,real⟩) add
    have setFrame : OwnedTreeFrame ⟨popped,before.owners⟩ ⟨added,before.owners⟩ := fun address role owned isTree =>
      ⟨sourceNativeGraphSetRun_addressFrame (privateAddress_notTree vcOwned owned isTree) add,rfl⟩
    have addedMemory := graphHierarchy_afterOwnedTreeFrame poppedMemory setFrame
    have addedVisit := (sourceNativeGraphSetRun_addressFrame (Ne.symm distinct) add).trans poppedVisit
    have dictionaryEqual : dictionary = .reference layout.dictionary := Option.some.inj (field.symm.trans addedMemory.hierarchy.children.fieldRead)
    have arrayEqual : array = layout.cell node := by
      rw [dictionaryEqual,labelled] at lookup
      exact Value.reference.inj (Option.some.inj (lookup.symm.trans (addedMemory.hierarchy.children.cellRead node)))
    have valuesEqual : values = encodeNodes layout.label (tree.children node) := by
      rw [arrayEqual] at typed
      exact Object.array.inj (Option.some.inj (typed.symm.trans (addedMemory.hierarchy.children.arrays node)))
    have childrenReal : ∀ child ∈ tree.children node, child ≠ root := by
      intro child belongs same
      have parent := encodedChildConsistency_decoded memory.consistent node child belongs
      rw [same,memory.rootNil] at parent
      cases parent
    have valuesDomain : RealNodeValues layout.label root values := by rw [valuesEqual]; exact realNodeValues_encoded childrenReal
    have extendedHeap : extended = replaceObject added visit (.array (remaining ++ values)) := by
      simpa only [deletionArrayExtend,addedVisit,Option.some.injEq] using extend.symm
    have extendFrame : OwnedTreeFrame ⟨added,before.owners⟩ ⟨extended,before.owners⟩ := fun address role owned isTree =>
      ⟨callerArrayExtend_addressFrame (privateAddress_notTree visitOwned owned isTree) extend,rfl⟩
    apply ih (graphHierarchy_afterOwnedTreeFrame addedMemory extendFrame) visitOwned vcOwned
      (visits := remaining ++ values) (members := next)
    · rw [extendedHeap]; simp [replaceObject]
    · intro value belongs
      rcases List.mem_append.mp belongs with old | child
      · exact remainingDomain value old
      · exact valuesDomain value child
    · exact (callerArrayExtend_addressFrame distinct extend).trans nextTyped
    · exact nextDomain

theorem sourceDeletionSubtree_realNodeContents {before after : OwnedHeap} {layout : ChildLayout N}
    {parents intervals reverse graph vc : Nat} {root target : N} {tree : HybridTree N}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (memory : GraphHierarchy before layout parents root tree) (realTarget : target ≠ root)
    (run : SourceDeletionSubtreeRun layout.tree (layout.label target) before vc after) :
    ∃ nodes : List N, after.heap vc = some (.set (encodeNodes layout.label nodes)) ∧ ∀ node ∈ nodes, node ≠ root := by
  cases run with
  | @call visited started after visit vc allocateVisit allocateVc loop =>
    have first := ownedTreeFrame_allocation storage.core.live allocateVisit
    have nextStorage := maintainedStorage_allocate storage allocateVisit
    have second := ownedTreeFrame_allocation nextStorage.core.live allocateVc
    have current := graphHierarchy_afterOwnedTreeFrame (graphHierarchy_afterOwnedTreeFrame memory first) second
    have visitOwned := (allocateOwned_old_frame nextStorage.core.live (allocateOwned_new_role allocateVisit).1 allocateVc).2.trans (allocateOwned_new_role allocateVisit).1
    have visitTyped := (allocateOwned_existingObjects allocateVc _ _ (allocateOwned_new_role allocateVisit).2).trans (allocateOwned_new_role allocateVisit).2
    have visitDomain : RealNodeValues layout.label root [.integer (layout.label target)] := by
      intro value member
      exact ⟨target,by simpa using member,realTarget⟩
    obtain ⟨values,typed,domain⟩ := sourceDeletionSubtreeLoop_realNodeValues current visitOwned (allocateOwned_new_role allocateVc).1 visitTyped visitDomain (allocateOwned_new_role allocateVc).2 (by intro value member; cases member) loop
    obtain ⟨nodes,encoded,real⟩ := realNodeValues_decoded domain
    exact ⟨nodes,by simpa only [encoded] using typed,real⟩

end LNF.Reducible.DfsD3
