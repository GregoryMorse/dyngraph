module

public import LNF.Reducible.SourceRebuildFirstRootPop
import LNF.Reducible.SourceRebuildExhaustionCoverage
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Real root-list payloads separate the source array from native cursors.
    Actual skip induction preserves that payload and decodes descended roots. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildRootNext_arrayContents {V : Type u} {heap after : Heap}
    {allsources address localIndex : Nat} {index : Int} {result : Option Int}
    {values : List Value} {label : Option V → Int}
    (contents : heap allsources = some (.array values))
    (real : ∀ value ∈ values, ∃ node : V, value = .integer (label (some node)))
    (cursor : heap address = some (.array [.reference allsources,.integer index]))
    (run : SourceRebuildNextRun none (.reference address) localIndex heap result after) :
    after allsources = some (.array values) := by
  have different : allsources ≠ address := by
    intro same
    have equal : values = [.reference allsources,.integer index] :=
      Object.array.inj (Option.some.inj (contents.symm.trans (by simpa [same] using cursor)))
    obtain ⟨node,impossible⟩ := real (.reference allsources) (by simp [equal])
    cases impossible
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    rw [arraySet_result cursor advance]
    exact (replaceObject_other _ _ _ _ different).trans contents
  | nativeDone => exact contents
  | sortedYield mode => cases mode
  | sortedDone mode => cases mode

theorem sourceRebuildRootNext_realMember {V : Type u} {heap after : Heap}
    {allsources address localIndex : Nat} {index nativeNode : Int}
    {values : List Value} {label : Option V → Int}
    (contents : heap allsources = some (.array values))
    (real : ∀ value ∈ values, ∃ node : V, value = .integer (label (some node)))
    (cursor : heap address = some (.array [.reference allsources,.integer index]))
    (run : SourceRebuildNextRun none (.reference address) localIndex heap (some nativeNode) after) :
    ∃ node : V, label (some node) = nativeNode ∧ .integer (label (some node)) ∈ values := by
  have observed := sourceRebuildNativeNext_rowObservation (values := values) cursor
    (by simp [sourceRebuildIterable,contents]) run
  have member : .integer nativeNode ∈ values := List.mem_of_getElem? observed.2
  obtain ⟨node,equal⟩ := real (.integer nativeNode) member
  have labelSame := Value.integer.inj equal.symm
  exact ⟨node,labelSame,by simpa only [labelSame] using member⟩

theorem sourceRebuildRootScan_realChild {V : Type u}
    {before after : OwnedHeap} {label : Option V → Int} {values : List Value}
    {tree children intervals reverse graph stack visited allsources address localIndex : Nat}
    {time finalTime index : Int}
    (contents : before.heap allsources = some (.array values))
    (real : ∀ value ∈ values, ∃ node : V, value = .integer (label (some node)))
    (cursor : before.heap address = some (.array [.reference allsources,.integer index]))
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none
      0 time (.reference address) localIndex before finalTime after) :
    finalTime = time + 1 ∨ ∃ child : V, ∃ descentBefore : OwnedHeap,
      .integer (label (some child)) ∈ values ∧
      nativeIntSetContains descentBefore.heap (.reference visited) (label (some child)) = some false ∧
      SourceRebuildDescendRun tree children stack 0 (label (some child))
        (.reference address) descentBefore after := by
  induction run generalizing index with
  | skip next guard tail ih =>
    have nextContents := sourceRebuildRootNext_arrayContents contents real cursor next
    have nextCursor := sourceRebuildNativeNext_cursorContents cursor next
    exact ih nextContents (by simpa using nextCursor)
  | @child localIndex before after nextHeap child next guard descend =>
    obtain ⟨decoded,labelSame,member⟩ := sourceRebuildRootNext_realMember contents real cursor next
    exact Or.inr ⟨decoded,⟨nextHeap,before.owners⟩,member,by simpa only [labelSame] using guard,
      by simpa only [labelSame] using descend⟩
  | exhausted next clock => exact Or.inl rfl


theorem sourceRedSeqRegistration_rebuildFirstRootScope {V : Type u}
    {origin initialized registered seeded sourced controls constructed after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {rebuildLayout : TreeConstructorLayout}
    {nodes : List V} {edges : List (V × V)} {label : Option V → Int} {root : V}
    {sources allsources stack visited intervals reverse : Nat} {finalTime : Int}
    (live : StorageLive origin) (rootLabel : label (some root) = 1)
    (virtualLabel : label none = 0) (injective : Function.Injective label)
    (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout (nodes.map (fun node => label (some node))) initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer (label (some root))]) = some sourced)
    (setup : SourceRebuildSetupRun sources layout.successors allsources stack visited sourced controls)
    (backendSeed : SourceBackendSeedRun rebuildLayout 0 false false intervals reverse controls constructed)
    (loop : SourceRebuildWhileRun rebuildLayout.tree rebuildLayout.successors intervals reverse layout.successors
      allsources stack visited none 1 constructed finalTime after) :
    ∃ (iterated : OwnedHeap) (nextTime : Int),
      SourceRebuildWhileRun rebuildLayout.tree rebuildLayout.successors intervals reverse layout.successors
        allsources stack visited none nextTime iterated finalTime after ∧
      (nextTime = 3 ∨ ∃ (child : V) (descentBefore : OwnedHeap) (cursor : Value),
        (child ∈ nodes ∨ child = root) ∧
        nativeIntSetContains descentBefore.heap (.reference visited) (label (some child)) = some false ∧
        SourceRebuildDescendRun rebuildLayout.tree rebuildLayout.successors stack 0
          (label (some child)) cursor descentBefore iterated) := by
  have initial := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have memory := sourceCallerInsertionRegisterLoop_memory initial registration
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have domain := sourceCallerInsertionRegisterLoop_graphDomain initial different
    (sourceRedSeqStateRun_graphDomain live init) registration
  have seededMemory := (sourceCallerSeedEdges_memoryDomain memory domain seed).1
  have sourcedLive := allocateOwned_live seededMemory.storage.core.live sourceArgument
  obtain ⟨entries,keys,seededTyped,order,keyCoverage⟩ :=
    sourceRedSeqRegistration_seedRealKeys live rootLabel init registration seed
  have sourceTyped := (allocateOwned_new_role sourceArgument).2
  have dictionaryTyped := (allocateOwned_existingObjects sourceArgument _ _ seededTyped).trans seededTyped
  obtain ⟨values,rootTyped,real,coverage,noZero⟩ :=
    sourceRedSeqRegistration_rootEnumerationLabels live rootLabel virtualLabel injective init registration seed sourceArgument setup
  have combined := sourceRebuildSetup_rootListContents sourceTyped dictionaryTyped setup
  have equal := Object.array.inj (Option.some.inj (rootTyped.symm.trans combined))
  rw [equal] at real coverage
  obtain ⟨popped,prepared,iterated,cursor,address,nextTime,prepare,receiver,cursorTyped,contents,scan,tail⟩ :=
    sourceRebuildSetupSeed_whileFirstRoot sourcedLive sourceTyped dictionaryTyped setup backendSeed loop
  have rootScan : SourceRebuildScanRun rebuildLayout.tree rebuildLayout.successors intervals reverse layout.successors
      stack visited none 0 2 (.reference address) 0 prepared nextTime iterated := by
    simpa only [receiver] using scan
  refine ⟨iterated,nextTime,tail,?_⟩
  rcases sourceRebuildRootScan_realChild contents real cursorTyped rootScan with exhausted | descended
  · exact Or.inl (by simpa using exhausted)
  · obtain ⟨child,descentBefore,member,guard,descend⟩ := descended
    obtain ⟨scopeNode,scope,same⟩ := (coverage (label (some child))).mp member
    have nodeSame : scopeNode = child := Option.some.inj (injective same)
    subst scopeNode
    exact Or.inr ⟨child,descentBefore,.reference address,scope,guard,descend⟩

end LNF.Reducible.DfsD3
