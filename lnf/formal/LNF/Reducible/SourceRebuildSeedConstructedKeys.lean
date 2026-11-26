module

public import LNF.Reducible.SourceRebuildWhileConstructedKeys
import LNF.Reducible.SourceRebuildFirstRootDescent

public section

/-! Actual setup and constructor discharge the finite native while premises.
    Clock allocation and the returned tuple frame existing native rows. No
    constructed universe, coverage or desired AFTER reads are assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceBackendSeed_nativeKeyRows {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SourceRebuildNativeHeader after layout.tree layout.successors layout.parents layout.rootChildren root ∧
    SnapshotDictionaryLists after.heap layout.successors (fun key => if key = root then some [] else none) [root] ∧
    after.heap layout.parents = some (.dictionary (fun key => if key = root then some .none else none) [root]) ∧
    SnapshotSameChildParentKeys (fun key => if key = root then some [] else none)
      (fun key => if key = root then some .none else none) := by
  obtain ⟨order,attributes⟩ := sourceBackendSeed_attributes run
  cases run with
  | seed tree clock =>
    obtain ⟨view,parents,consistent,unique⟩ := sourceTreeConstructor_childParentConsistency tree
    have roots := (sourceTreeConstructor_payloads tree).2.2.2.1
    cases clock with
    | dictionaries interval rev =>
      have view1 := snapshotDictionaryLists_existingFrame view (allocateOwned_existingObjects interval)
      have view2 := snapshotDictionaryLists_existingFrame view1 (allocateOwned_existingObjects rev)
      have parents1 := (allocateOwned_existingObjects interval _ _ parents).trans parents
      have parents2 := (allocateOwned_existingObjects rev _ _ parents1).trans parents1
      have roots1 := (allocateOwned_existingObjects interval _ _ roots).trans roots
      have roots2 := (allocateOwned_existingObjects rev _ _ roots1).trans roots1
      refine ⟨⟨⟨_,order,attributes⟩,?_,?_,?_,?_,⟨[],roots2⟩⟩,view2,parents2,?_⟩
      · cases depth <;> simp [readAttribute,attributes,constructorAttributes,attributePut]
      · cases depth <;> simp [readAttribute,attributes,constructorAttributes,attributePut]
      · cases depth <;> simp [readAttribute,attributes,constructorAttributes,attributePut]
      · cases depth <;> simp [readAttribute,attributes,constructorAttributes,attributePut]
      · intro key
        by_cases same : key = root <;> simp [same]

theorem sourceRebuildSeed_constructedKeys {before controls constructed : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before)
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed) :
    ∃ tuple,
      SourceRebuildNativeHeader constructed layout.tree layout.successors layout.parents layout.rootChildren 0 ∧
      SnapshotDictionaryLists constructed.heap layout.successors (fun key => if key = 0 then some [] else none) [0] ∧
      constructed.heap layout.parents = some (.dictionary (fun key => if key = 0 then some .none else none) [0]) ∧
      SnapshotSameChildParentKeys (fun key => if key = 0 then some [] else none)
        (fun key => if key = 0 then some .none else none) ∧
      SourceRebuildPendingStack constructed stack [(tuple,0,.none)] ∧
      SourceRebuildPendingKeyRows [(tuple,0,.none)] [] (some 0) ∧
      constructed.owners visited = some (.privateStorage 3) ∧
      constructed.heap visited = some (.set []) ∧
      SourceRebuildConstructedKeys (fun key => if key = 0 then some [] else none) 0 [] (some 0) := by
  obtain ⟨controlsLive,rootOwned⟩ := sourceRebuildSetup_rootListOwned live setup
  obtain ⟨tuple,tupleOwner,tupleTyped,stackOwner,stackTyped,different,rootDifferent⟩ :=
    sourceRebuildSetup_initialStack live setup
  obtain ⟨constructedLive,frame⟩ := sourceBackendSeed_privateFrame controlsLive seed
  have finalTupleOwner := (frame tuple 12 tupleOwner).2.trans tupleOwner
  have finalTupleTyped := (frame tuple 12 tupleOwner).1.trans tupleTyped
  have finalStackOwner := (frame stack 2 stackOwner).2.trans stackOwner
  have finalStackTyped := (frame stack 2 stackOwner).1.trans stackTyped
  have visitedOwner : controls.owners visited = some (.privateStorage 3) := by
    cases setup with
    | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
      exact (allocateOwned_new_role initialVisited).1
  obtain ⟨header,view,parents,sameKeys⟩ := sourceBackendSeed_nativeKeyRows seed
  refine ⟨tuple,header,view,parents,sameKeys,?_,?_,
    (frame visited 3 visitedOwner).2.trans visitedOwner,sourceRebuildSetupSeed_emptyVisited live setup seed,?_⟩
  · refine ⟨finalStackOwner,by simpa using finalStackTyped,?_,?_⟩
    · intro row member
      have equal : row = (tuple,0,Value.none) := by simpa using member
      subst row
      exact ⟨finalTupleOwner,finalTupleTyped⟩
    · intro row member
      have equal : row = (tuple,0,Value.none) := by simpa using member
      subst row
      exact Or.inl rfl
  · exact ⟨[],tuple,rfl,by simp [SourceRebuildInitializedKeyRows],by simp⟩
  · intro key
    by_cases same : key = 0
    · simp [same]
    · simp [same,Ne.symm same]

theorem sourceWholeRebuild_constructedKeys {heap : Heap} {after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat}
    (reads : NativeGraphInputReads heap graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none
      (taggedNativeGraph heap graph) after) :
    ∃ childAfter parentAfter childOrderAfter parentOrderAfter current,
      SnapshotDictionaryLists after.heap layout.successors childAfter childOrderAfter ∧
      after.heap layout.parents = some (.dictionary parentAfter parentOrderAfter) ∧
      after.heap visited = some (.set current) ∧
      SnapshotSameChildParentKeys childAfter parentAfter ∧
      SourceRebuildConstructedKeys childAfter 0 current none := by
  obtain ⟨live,registry⟩ := nativeGraphInput_registry reads
  cases run with
  | rebuild setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    obtain ⟨tuple,header,view,parentTyped,sameKeys,pending,keyRows,visitedOwned,visitedTyped,keys⟩ :=
      sourceRebuildSeed_constructedKeys live setup seed
    obtain ⟨childAfter,parentAfter,childOrderAfter,parentOrderAfter,current,
        finalView,finalParents,finalVisited,finalSame,finalKeys⟩ :=
      sourceRebuildWhile_constructedKeys storage header view parentTyped sameKeys pending keyRows visitedOwned
        visitedTyped keys (Or.inr rfl) loop
    exact ⟨childAfter,parentAfter,childOrderAfter,parentOrderAfter,current,
      snapshotDictionaryLists_existingFrame finalView (allocateOwned_existingObjects returnTuple),
      (allocateOwned_existingObjects returnTuple _ _ finalParents).trans finalParents,
      (allocateOwned_existingObjects returnTuple _ _ finalVisited).trans finalVisited,finalSame,finalKeys⟩

end LNF.Reducible.DfsD3
