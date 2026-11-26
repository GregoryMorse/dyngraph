module

public import LNF.Reducible.SourceRebuildCompletedPosts
import LNF.Reducible.SourceWholeRebuildIntervalPayloads
import LNF.Reducible.SourceWholeRebuildPendingStack

public section

/-! Empty clock and executed native loop establish completed two-integer rows.
    Caller scope is the existing fixed-vertex registration/seed-edge domain. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceBackendSeed_noUnfinishedPosts {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    ∀ candidate, ¬ SourceRebuildUnfinishedPost after.heap intervals candidate := by
  cases run with
  | seed tree clock =>
    cases clock with
    | dictionaries interval rev =>
      have empty := (allocateOwned_new_role interval).2
      have frame := allocateOwned_existingObjects rev _ _ empty
      intro candidate unfinished
      obtain ⟨cell,start,read,_⟩ := unfinished
      simp [readSubscript,frame,empty] at read

theorem sourceWholeRebuild_noUnfinishedPosts {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    ∀ candidate, ¬ SourceRebuildUnfinishedPost after.heap intervals candidate := by
  cases run with
  | @rebuild controls constructed looped after finalTime returnedTuple setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    have initialShape := sourceBackendSeed_intervalPayloadShape seed
    obtain ⟨tuple,pending⟩ := sourceRebuildSetupSeed_pendingStack live setup seed
    have initialCoverage : SourceRebuildPendingPostCoverage constructed.heap intervals [(tuple,0,.none)] := by
      intro candidate unfinished
      exact False.elim (sourceBackendSeed_noUnfinishedPosts seed candidate unfinished)
    obtain ⟨attributeOrder,attributes⟩ := sourceBackendSeed_attributes seed
    have childField : readAttribute constructed.heap (.reference layout.tree) "succ" = some (.reference layout.successors) := by
      simp [readAttribute,attributes,constructorAttributes,attributePut]
    have closed := sourceRebuildWhile_completedPosts storage pending childField initialShape initialCoverage loop
    have shape := sourceRebuildWhile_intervalPayloadShape storage pending.owned childField initialShape loop
    have current := sourceRebuildWhile_maintained storage loop
    obtain ⟨clock⟩ := current.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have typed := clock.intervalHeap
    rw [← same] at typed
    have dictionaryFrame := allocateOwned_existingObjects returnTuple _ _ typed
    intro candidate unfinished
    obtain ⟨cell,start,read,array⟩ := unfinished
    have previous : readSubscript looped.heap (.reference intervals) (.integer candidate) = some (.reference cell) :=
      by simpa only [readSubscript,dictionaryFrame] using read
    obtain ⟨address,entry,post,reference,beforeArray⟩ := shape candidate _ previous
    have equal : cell = address := Value.reference.inj reference
    subst address
    have arrayFrame := allocateOwned_existingObjects returnTuple _ _ beforeArray
    exact closed candidate ⟨cell,start,previous,arrayFrame.symm.trans array⟩

theorem sourceWholeRebuild_completedIntervalPayloads {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    ∀ node value, readSubscript after.heap (.reference intervals) (.integer node) = some value →
      ∃ cell start post, value = .reference cell ∧
        after.heap cell = some (.array [.integer start,.integer post]) := by
  have shape := sourceWholeRebuild_intervalPayloadShape live registry run
  have closed := sourceWholeRebuild_noUnfinishedPosts live registry run
  intro node value read
  obtain ⟨cell,start,post,reference,array⟩ := shape node value read
  cases post with
  | none =>
    exact False.elim (closed node ⟨cell,start,by simpa only [reference] using read,array⟩)
  | some time => exact ⟨cell,start,time,reference,array⟩

theorem sourceRedSeqRegistration_wholeRebuildCompletedIntervals {V : Type u}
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
    ∀ node : V, ∃ cell start post,
      readSubscript after.heap (.reference intervals) (.integer (label (some node))) = some (.reference cell) ∧
      after.owners cell = some (.intervalList (label (some node))) ∧
      after.heap cell = some (.array [.integer start,.integer post]) := by
  have references := sourceRedSeqRegistration_wholeRebuildIntervalReferences live rootLabel virtualLabel injective
    covered init registration seed sourceArgument run
  obtain ⟨sourcedLive,sourcedRegistry,sourceTyped,inputEntries,inputKeys,inputDictionary⟩ :=
    sourceRedSeqRegistration_rebuildInputDomain live init registration seed sourceArgument
  have payloads := sourceWholeRebuild_completedIntervalPayloads sourcedLive sourcedRegistry run
  intro node
  obtain ⟨cell,read,owned⟩ := references node
  obtain ⟨address,start,post,reference,array⟩ := payloads (label (some node)) (.reference cell) read
  have same : cell = address := Value.reference.inj reference
  subst address
  exact ⟨cell,start,post,read,owned,array⟩

end LNF.Reducible.DfsD3
