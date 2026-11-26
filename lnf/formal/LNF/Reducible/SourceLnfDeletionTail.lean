module

public import LNF.Reducible.SourceLnfDeletionCycle

public section

/-! Complete selected deletion tail, including the UNUSED term=LCA/header
    read, initial seeds, demotion, actual body allocation, outer cycle and
    final worklist. Normal finite successful reads are modeled; neither
    implicit-error absence nor total termination is a theorem here. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfDeletionTailRun (capture : SourceLnfClosureCapture) (layout : SourceLnfStateLayout)
    (cache work : Nat) (head source target : Int) (before : OwnedHeap) : OwnedHeap → Prop where
  | execute {lca term finalHead : Int} {seeds body : Nat} {seeded demoted bodied cycled after : OwnedHeap}
      (ancestor : HeapTreeLcaRun before.heap (.reference capture.tree) (.integer source) (.integer target) (.integer lca))
      (unusedRead : sourceLnfIntSubscript before.heap layout.headers lca = some term)
      (initial : SourceLnfDeletionSeedsRun capture layout cache seeds head head head none before seeded)
      (demote : SourceLnfDeletionDemoteRun layout capture.pred seeds head seeded demoted)
      (allocate : allocateOwned demoted body (.privateStorage 75) (.set []) = some bodied)
      (cycle : SourceLnfDeletionCycleRun capture layout cache work body head seeds head bodied finalHead cycled)
      (finish : SourceLnfDeletionWorkLoopRun capture layout cache work seeds body head finalHead false cycled after) :
      SourceLnfDeletionTailRun capture layout cache work head source target before after

theorem sourceLnfDeletionTailRun_effects {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache work : Nat} {head source target : Int}
    (run : SourceLnfDeletionTailRun capture layout cache work head source target before after) : SourceLnfEffectHistory before after := by
  cases run with
  | execute ancestor unusedRead initial demote allocate cycle finish =>
    exact sourceLnfEffectHistory_trans (sourceLnfDeletionSeedsRun_effects initial)
      (sourceLnfEffectHistory_trans (sourceLnfDeletionDemoteRun_effects demote)
        (.allocate allocate (sourceLnfEffectHistory_trans (sourceLnfDeletionCycleRun_effects cycle) (sourceLnfDeletionWorkLoopRun_effects finish))))

theorem sourceLnfDeletionTailRun_result {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache work children reverse succ : Nat} {head source target : Int}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred) (memory : SourceLnfStateMemory before layout)
    (cacheOwned : before.owners cache = some (.privateStorage 70)) (workOwned : before.owners work = some (.privateStorage 72))
    (run : SourceLnfDeletionTailRun capture layout cache work head source target before after) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  cases run with
  | execute ancestor unusedRead initial demote allocate cycle finish =>
    have first := sourceLnfDeletionSeedsRun_result storage memory cacheOwned initial
    have seededOwners := sourceLnfEffectHistory_oldOwners storage.core.live (sourceLnfDeletionSeedsRun_effects initial)
    have second := sourceLnfDeletionDemoteRun_result first.1 first.2.1 demote
    have demotedOwners := sourceLnfEffectHistory_oldOwners first.1.core.live (sourceLnfDeletionDemoteRun_effects demote)
    have third := sourceLnfDeletion_allocate second.1 second.2.1 allocate
    have allocatedOwners := sourceLnfEffectHistory_oldOwners second.1.core.live (.allocate allocate (.done _))
    have cacheNow := allocatedOwners _ _ (demotedOwners _ _ (seededOwners _ _ cacheOwned))
    have workNow := allocatedOwners _ _ (demotedOwners _ _ (seededOwners _ _ workOwned))
    have seedsNow := allocatedOwners _ _ (demotedOwners _ _ first.2.2.2)
    have bodyNow := (allocateOwned_new_role allocate).1
    have fourth := sourceLnfDeletionCycleRun_result third.1 third.2.1 cacheNow workNow seedsNow bodyNow cycle
    have cycledOwners := sourceLnfEffectHistory_oldOwners third.1.core.live (sourceLnfDeletionCycleRun_effects cycle)
    have fifth := sourceLnfDeletionWorkLoopRun_result fourth.1 fourth.2.1 (cycledOwners _ _ cacheNow)
      (cycledOwners _ _ workNow) (cycledOwners _ _ seedsNow) (cycledOwners _ _ bodyNow) finish
    exact ⟨fifth.1,fifth.2.1,sourceLnfDeletionFrame_trans first.2.2.1 (sourceLnfDeletionFrame_trans second.2.2
      (sourceLnfDeletionFrame_trans third.2.2 (sourceLnfDeletionFrame_trans fourth.2.2 fifth.2.2)))⟩

end LNF.Reducible.DfsD3
