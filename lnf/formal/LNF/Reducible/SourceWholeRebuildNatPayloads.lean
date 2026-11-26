module

public import LNF.Reducible.SourceRebuildIntervalNonnegativeLoop
import LNF.Reducible.SourceWholeRebuildCompletedPosts

public section

/-! Empty clock and literal time-one loop derive nonnegative payloads.
Executed completion discharges None posts and permits actual Nat projection. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceBackendSeed_intervalPayloadNonnegative {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SourceIntervalPayloadNonnegativeShape after.heap intervals := by
  cases run with
  | seed tree clock =>
    cases clock with
    | dictionaries interval rev =>
      have empty := (allocateOwned_new_role interval).2
      have frame := allocateOwned_existingObjects rev _ _ empty
      intro node value read
      simp [readSubscript,frame,empty] at read

theorem sourceWholeRebuild_intervalPayloadNonnegative {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order before after) :
    SourceIntervalPayloadNonnegativeShape after.heap intervals := by
  cases run with
  | @rebuild controls constructed looped after finalTime returnedTuple setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    have initialShape := sourceBackendSeed_intervalPayloadNonnegative seed
    have stackOwned := sourceRebuildSetupSeed_stackOwner live setup seed
    obtain ⟨attributeOrder,attributes⟩ := sourceBackendSeed_attributes seed
    have childField : readAttribute constructed.heap (.reference layout.tree) "succ" = some (.reference layout.successors) := by
      simp [readAttribute,attributes,constructorAttributes,attributePut]
    have shape := sourceRebuildWhile_intervalPayloadNonnegative (by omega) storage stackOwned childField initialShape loop
    have current := sourceRebuildWhile_maintained storage loop
    obtain ⟨clock⟩ := current.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have typed := clock.intervalHeap
    rw [← same] at typed
    have dictionaryFrame := allocateOwned_existingObjects returnTuple _ _ typed
    intro node value read
    have previous : readSubscript looped.heap (.reference intervals) (.integer node) = some value :=
      by simpa only [readSubscript,dictionaryFrame] using read
    obtain ⟨address,start,post,reference,array,startBound,postBound⟩ := shape node value previous
    exact ⟨address,start,post,reference,(allocateOwned_existingObjects returnTuple _ _ array).trans array,startBound,postBound⟩

theorem sourceWholeRebuild_completedNatPayloads {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    ∀ node value, readSubscript after.heap (.reference intervals) (.integer node) = some value →
      ∃ cell start post : Nat, value = .reference cell ∧
        after.heap cell = some (.array [.integer (Int.ofNat start),.integer (Int.ofNat post)]) := by
  have shape := sourceWholeRebuild_intervalPayloadNonnegative live registry run
  have closed := sourceWholeRebuild_noUnfinishedPosts live registry run
  intro node value read
  obtain ⟨cell,start,post,reference,array,startBound,postBound⟩ := shape node value read
  cases post with
  | none =>
    exact False.elim (closed node ⟨cell,start,by simpa only [reference] using read,array⟩)
  | some stamp =>
    have bound := postBound stamp rfl
    refine ⟨cell,start.toNat,stamp.toNat,reference,?_⟩
    change after.heap cell = some (.array [.integer (start.toNat : Int),.integer (stamp.toNat : Int)])
    simpa only [Int.toNat_of_nonneg startBound,Int.toNat_of_nonneg bound,sourceIntervalPostValue] using array

end LNF.Reducible.DfsD3
