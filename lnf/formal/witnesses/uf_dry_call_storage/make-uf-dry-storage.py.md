import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s=(f/'SourceUfDryRunExtend.lean').read_text()
effects=s[s.index('private inductive DryEffects'):s.index('private theorem effects_dictionary')]
new='''import LNF.Reducible.SourceUfDryCallRestoreRows
import LNF.Reducible.SourceLnfEffectHistory

/-! Live owner roles and the DFS tree-field registry through every actual finite
    dry-call outcome, including fresh native sets and path compression. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+effects+'''
theorem sourceUfScalarWrites_live {before after : OwnedHeap}
    (live : StorageLive before) (run : SourceUfScalarWrites before after) : StorageLive after := by
  induction run with
  | done => exact live
  | next scalar write tail ih => exact ih (ownedTreeAttributeAssign_live live write)

private theorem effects_storage {before after : OwnedHeap} {tree : Nat}
    (live : StorageLive before) (registry : TreeFieldRegistry before tree)
    (run : DryEffects before after) :
    StorageLive after ∧ TreeFieldRegistry after tree ∧
      (∀ address role, before.owners address = some role → after.owners address = some role) := by
  induction run with
  | done => exact ⟨live, registry, fun _ _ owned => owned⟩
  | allocate run tail ih =>
    obtain ⟨currentLive,currentRegistry,oldOwners⟩ :=
      ih (allocateOwned_live live run) (treeFieldRegistry_allocate live registry run)
    exact ⟨currentLive,currentRegistry,fun address role owned =>
      oldOwners address role ((allocateOwned_old_frame live owned run).2.trans owned)⟩
  | set run tail ih =>
    have currentLive := sourceLnfEffectHistory_live live (sourceLnfNativeSet_effectHistory run)
    have currentRegistry : TreeFieldRegistry ⟨_,before.owners⟩ tree := by
      rcases sourceNativeGraphSetRun_primitive run with same | mutation
      · simpa only [same] using registry
      · exact (treeFieldRegistry_set registry mutation).1
    exact ih currentLive currentRegistry
  | find run tail ih =>
    have scalar := sourceUfFind_scalarWrites run
    obtain ⟨currentLive,currentRegistry,oldOwners⟩ :=
      ih (sourceUfScalarWrites_live live scalar) (sourceUfScalarWrites_treeRegistry registry scalar)
    exact ⟨currentLive,currentRegistry,fun address role owned =>
      oldOwners address role (by simpa only [sourceUfScalarWrites_owners scalar] using owned)⟩

theorem sourceUfDryRunExtend_storage {before after : OwnedHeap} {layout : UfDryRunLayout}
    {head : Int} {seeds body tree : Nat} {result : UfDryRunOutcome}
    (live : StorageLive before) (registry : TreeFieldRegistry before tree)
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) :
    StorageLive after ∧ TreeFieldRegistry after tree ∧
      (∀ address role, before.owners address = some role → after.owners address = some role) := by
  exact effects_storage live registry (run_effects run)

theorem sourceUfDryCall_storage {before after : OwnedHeap} {layout : UfDryRunLayout}
    {x y : Int} {body tree : Nat} {result : UfDryRunOutcome}
    (live : StorageLive before) (registry : TreeFieldRegistry before tree)
    (run : SourceUfDryCallRun layout x y before after result body) :
    StorageLive after ∧ TreeFieldRegistry after tree ∧
      (∀ address role, before.owners address = some role → after.owners address = some role) := by
  cases run with
  | call dispatch argument callee =>
    exact effects_storage live registry (.allocate argument (run_effects callee))

end LNF.Reducible.DfsD3
'''
(f/'SourceUfDryCallStorage.lean').write_text(new)
