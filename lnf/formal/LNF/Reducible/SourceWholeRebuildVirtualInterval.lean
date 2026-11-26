module

import LNF.Reducible.SourceRebuildFirstRootDescent
public import LNF.Reducible.SourceWholeRebuildCompletedPosts

public section

/-! Virtual-root clock row existence follows executed first entry and visited
    monotonicity. Completed payloads follow the actual whole finite native loop. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceWholeRebuild_virtualVisited {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat}
    {sourceValues : List Value} {entries : Int → Option Value} {keys : List Int}
    (live : StorageLive before)
    (sourceTyped : before.heap sources = some (.array sourceValues))
    (dictionaryTyped : before.heap graph = some (.dictionary entries keys))
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    nativeIntSetContains after.heap (.reference visited) 0 = some true := by
  cases run with
  | @rebuild controls constructed looped finalState finalTime returnedTuple setup seed loop returnTuple =>
    have current : ∃ values : List Value, looped.heap visited = some (.set values) ∧ .integer 0 ∈ values := by
      cases loop with
      | done guard =>
        obtain ⟨tuple,tupleTyped,stackTyped,different,rootDifferent⟩ := sourceRebuildSetupSeed_initialStack live setup seed
        simp [sourceArrayLength,stackTyped] at guard
      | step length notEmpty pop nodeRead preRead prepare scan tail =>
        obtain ⟨nodeZero,preNone,stackEmpty,contents⟩ :=
          sourceRebuildSetupSeed_firstPopRoot live sourceTyped dictionaryTyped setup seed pop nodeRead preRead
        subst_vars
        obtain ⟨middle,middleTyped,membership⟩ := sourceRebuildSetupSeed_firstVisitedRoot live setup seed pop prepare
        have frame := sourceRebuildScan_visitedFrame scan visited middle middleTyped
        obtain ⟨values,typed,subset⟩ := sourceRebuildWhile_visitedMonotone (frame.trans middleTyped) tail
        exact ⟨values,typed,subset (.integer 0) ((membership (.integer 0)).mpr rfl)⟩
    obtain ⟨values,typed,member⟩ := current
    have afterTyped := (allocateOwned_existingObjects returnTuple _ _ typed).trans typed
    simp only [nativeIntSetContains,afterTyped]
    simp [member]

theorem sourceWholeRebuild_virtualCompletedInterval {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat}
    {sourceValues : List Value} {entries : Int → Option Value} {keys : List Int}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (sourceTyped : before.heap sources = some (.array sourceValues))
    (dictionaryTyped : before.heap graph = some (.dictionary entries keys))
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    ∃ cell start post,
      readSubscript after.heap (.reference intervals) (.integer 0) = some (.reference cell) ∧
      after.owners cell = some (.intervalList 0) ∧
      after.heap cell = some (.array [.integer start,.integer post]) := by
  have member := sourceWholeRebuild_virtualVisited live sourceTyped dictionaryTyped run
  obtain ⟨cell,read,owned⟩ := sourceWholeRebuild_visitedIntervalReferences live registry run 0 member
  obtain ⟨address,start,post,reference,array⟩ := sourceWholeRebuild_completedIntervalPayloads live registry run 0 (.reference cell) read
  have same : cell = address := Value.reference.inj reference
  subst address
  exact ⟨cell,start,post,read,owned,array⟩

end LNF.Reducible.DfsD3
