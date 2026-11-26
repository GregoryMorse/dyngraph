module

public import LNF.Reducible.SourceRebuildPendingLoop
import LNF.Reducible.SourceRebuildSetupContinuation
import LNF.Reducible.SourceDfsRebuildRun

public section

/-! Actual setup/seed establish the pending invariant; the actual finite native
    loop and return allocation yield an empty stack. No coverage/termination claim. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildSetupSeed_pendingStack {before controls constructed : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before)
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed) :
    ∃ tuple, SourceRebuildPendingStack constructed stack [(tuple,0,.none)] := by
  obtain ⟨controlsLive,rootOwner⟩ := sourceRebuildSetup_rootListOwned live setup
  obtain ⟨tuple,tupleOwner,tupleTyped,stackOwner,stackTyped,different,rootDifferent⟩ :=
    sourceRebuildSetup_initialStack live setup
  have frame := (sourceBackendSeed_privateFrame controlsLive seed).2
  refine ⟨tuple,?_,?_,?_,?_⟩
  · exact (frame stack 2 stackOwner).2.trans stackOwner
  · simpa using (frame stack 2 stackOwner).1.trans stackTyped
  · intro row member
    simp only [List.mem_singleton] at member
    subst row
    exact ⟨(frame tuple 12 tupleOwner).2.trans tupleOwner,
      (frame tuple 12 tupleOwner).1.trans tupleTyped⟩
  · intro row member
    simp only [List.mem_singleton] at member
    subst row
    exact Or.inl rfl

theorem sourceWholeRebuild_pendingStackEmpty {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    SourceRebuildPendingStack after stack [] := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    obtain ⟨tuple,pending⟩ := sourceRebuildSetupSeed_pendingStack live setup seed
    obtain ⟨attributeOrder,attributes⟩ := sourceBackendSeed_attributes seed
    have empty := sourceRebuildWhile_pendingStack_empty storage pending
      (by simp [readAttribute,attributes,constructorAttributes,attributePut]) loop
    have loopStorage := sourceRebuildWhile_maintained storage loop
    have frame := allocateOwned_old_frame loopStorage.core.live empty.owned returnTuple
    refine ⟨frame.2.trans empty.owned,?_,?_,?_⟩
    · exact frame.1.trans empty.contents
    · intro row member
      cases member
    · intro row member
      cases member

end LNF.Reducible.DfsD3
