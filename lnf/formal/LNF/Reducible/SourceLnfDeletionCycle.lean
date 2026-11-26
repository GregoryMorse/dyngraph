module

public import LNF.Reducible.SourceLnfDeletionWorkSteps

public section

/-! Literal all(any(...)) shortcut and outer drain/reseed loop. Successful
    finite runs retain the CURRENT newhead read even when work is empty.
    No termination, oracle correctness or chosen final header premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def sourceLnfDeletionAnyAncestor (heap : Heap) (intervals : Nat) (node : Int) : List Int → Option Bool
  | [] => some false
  | seed :: rest => do
    let ancestor ← sourceCallerAncestor heap intervals node seed
    if ancestor then return true
    sourceLnfDeletionAnyAncestor heap intervals node rest

def sourceLnfDeletionAllCovered (heap : Heap) (intervals : Nat) (seeds : List Int) : List Int → Option Bool
  | [] => some true
  | node :: rest => do
    let covered ← sourceLnfDeletionAnyAncestor heap intervals node seeds
    if !covered then return false
    sourceLnfDeletionAllCovered heap intervals seeds rest

def sourceLnfDeletionShortcut (heap : Heap) (intervals work seeds : Nat) : Option Bool := do
  let nodes ← deletionSetInts heap (.reference work)
  if nodes.isEmpty then return true
  let candidates ← deletionSetInts heap (.reference seeds)
  sourceLnfDeletionAllCovered heap intervals candidates nodes

def sourceLnfDeletionBreakGuard (heap : Heap) (work : Nat) (newHead : Int) : Option Bool := do
  if newHead = 0 then return true
  let size ← deletionSetLength heap work
  return size = 0

inductive SourceLnfDeletionCycleRun (capture : SourceLnfClosureCapture) (layout : SourceLnfStateLayout)
    (cache work body : Nat) (head : Int) : Nat → Int → OwnedHeap → Int → OwnedHeap → Prop where
  | shortcut {seeds : Nat} {newHead : Int} {state : OwnedHeap}
      (guard : sourceLnfDeletionShortcut state.heap capture.overlay.intervals work seeds = some true) :
      SourceLnfDeletionCycleRun capture layout cache work body head seeds newHead state newHead state
  | stopped {seeds : Nat} {newHead nextHead : Int} {before drained : OwnedHeap}
      (guard : sourceLnfDeletionShortcut before.heap capture.overlay.intervals work seeds = some false)
      (drain : SourceLnfDeletionWorkLoopRun capture layout cache work seeds body head newHead true before drained)
      (read : sourceLnfIntSubscript drained.heap layout.headers newHead = some nextHead)
      (stop : sourceLnfDeletionBreakGuard drained.heap work nextHead = some true) :
      SourceLnfDeletionCycleRun capture layout cache work body head seeds newHead before nextHead drained
  | advance {seeds nextSeeds : Nat} {newHead nextHead finalHead : Int} {before drained seeded after : OwnedHeap}
      (guard : sourceLnfDeletionShortcut before.heap capture.overlay.intervals work seeds = some false)
      (drain : SourceLnfDeletionWorkLoopRun capture layout cache work seeds body head newHead true before drained)
      (read : sourceLnfIntSubscript drained.heap layout.headers newHead = some nextHead)
      (stop : sourceLnfDeletionBreakGuard drained.heap work nextHead = some false)
      (reseed : SourceLnfDeletionSeedsRun capture layout cache nextSeeds nextHead head nextHead (some body) drained seeded)
      (tail : SourceLnfDeletionCycleRun capture layout cache work body head nextSeeds nextHead seeded finalHead after) :
      SourceLnfDeletionCycleRun capture layout cache work body head seeds newHead before finalHead after

theorem sourceLnfDeletionCycleRun_effects {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache work seeds body : Nat} {head newHead finalHead : Int}
    (run : SourceLnfDeletionCycleRun capture layout cache work body head seeds newHead before finalHead after) : SourceLnfEffectHistory before after := by
  induction run with
  | shortcut => exact .done _
  | stopped guard drain read stop => exact sourceLnfDeletionWorkLoopRun_effects drain
  | advance guard drain read stop reseed tail ih =>
    exact sourceLnfEffectHistory_trans (sourceLnfDeletionWorkLoopRun_effects drain)
      (sourceLnfEffectHistory_trans (sourceLnfDeletionSeedsRun_effects reseed) ih)

theorem sourceLnfDeletionCycleRun_result {before after : OwnedHeap} {capture : SourceLnfClosureCapture} {layout : SourceLnfStateLayout}
    {cache work seeds body children reverse succ : Nat} {head newHead finalHead : Int}
    (storage : CallerGraphStorage before capture.tree children capture.overlay.intervals reverse succ capture.pred) (memory : SourceLnfStateMemory before layout)
    (cacheOwned : before.owners cache = some (.privateStorage 70)) (workOwned : before.owners work = some (.privateStorage 72))
    (seedsOwned : before.owners seeds = some (.privateStorage 73)) (bodyOwned : before.owners body = some (.privateStorage 75))
    (run : SourceLnfDeletionCycleRun capture layout cache work body head seeds newHead before finalHead after) :
    CallerGraphStorage after capture.tree children capture.overlay.intervals reverse succ capture.pred ∧ SourceLnfStateMemory after layout ∧ SourceLnfDeletionFrame before after := by
  induction run with
  | shortcut => exact ⟨storage,memory,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | stopped guard drain read stop => exact sourceLnfDeletionWorkLoopRun_result storage memory cacheOwned workOwned seedsOwned bodyOwned drain
  | advance guard drain read stop reseed tail ih =>
    have first := sourceLnfDeletionWorkLoopRun_result storage memory cacheOwned workOwned seedsOwned bodyOwned drain
    have owners := sourceLnfEffectHistory_oldOwners storage.core.live (sourceLnfDeletionWorkLoopRun_effects drain)
    have second := sourceLnfDeletionSeedsRun_result first.1 first.2.1 (owners _ _ cacheOwned) reseed
    have nextOwners := sourceLnfEffectHistory_oldOwners first.1.core.live (sourceLnfDeletionSeedsRun_effects reseed)
    have third := ih second.1 second.2.1 (nextOwners _ _ (owners _ _ cacheOwned))
      (nextOwners _ _ (owners _ _ workOwned)) second.2.2.2 (nextOwners _ _ (owners _ _ bodyOwned))
    exact ⟨third.1,third.2.1,sourceLnfDeletionFrame_trans first.2.2 (sourceLnfDeletionFrame_trans second.2.2.1 third.2.2)⟩

end LNF.Reducible.DfsD3
