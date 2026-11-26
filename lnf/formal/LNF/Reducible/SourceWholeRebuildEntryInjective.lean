module

public import LNF.Reducible.SourceRebuildWhileEntryInjective
import LNF.Reducible.SourceRebuildSeedConstructedKeys

public section

/-! Empty seed and actual native rebuild derive entry-time injectivity. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceBackendSeed_preInjective {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SourceIntervalPreInjective after.heap intervals := by
  intro a b start left right
  obtain ⟨cell,post,read,array⟩ := left
  have shape := sourceBackendSeed_intervalPayloadBelow (ceiling := start) run
  have below := sourceIntervalEntryAt_below shape ⟨cell,post,read,array⟩
  omega

theorem sourceWholeRebuild_preInjective {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    SourceIntervalPreInjective after.heap intervals := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    obtain ⟨tuple,header,view,parentTyped,sameKeys,pending,keyRows,visitedOwned,visitedTyped,keys⟩ :=
      sourceRebuildSeed_constructedKeys live setup seed
    have loopUnique := sourceRebuildWhile_preInjective storage header view parentTyped sameKeys
      pending keyRows visitedOwned visitedTyped keys (Or.inr rfl)
      (sourceBackendSeed_intervalPayloadBelow seed) (sourceBackendSeed_preInjective seed) loop
    have current := sourceRebuildWhile_maintained storage loop
    exact sourceIntervalPreInjective_ofFrames loopUnique
      (fun _ _ => sourceRebuildAllocation_entryAt_iff current returnTuple)

end LNF.Reducible.DfsD3
