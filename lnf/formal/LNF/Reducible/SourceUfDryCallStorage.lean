module

public import LNF.Reducible.SourceUfDryCallRestoreRows
import LNF.Reducible.SourceLnfEffectHistory
public import LNF.Reducible.SourceUfRestoreEntryMemory

public section

/-! Live owner roles and the DFS tree-field registry through every actual finite
    dry-call outcome, including fresh native sets and path compression. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private inductive DryEffects : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : DryEffects state state
  | allocate {before middle after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
      (run : allocateOwned before address role object = some middle) (tail : DryEffects middle after) : DryEffects before after
  | set {before after : OwnedHeap} {middle : Heap} {method : NativeGraphSetMethod} {receiver : Value} {value : Int}
      (run : SourceNativeGraphSetRun method before.heap receiver value middle)
      (tail : DryEffects ⟨middle,before.owners⟩ after) : DryEffects before after
  | find {before middle after : OwnedHeap} {lp : Nat} {v rv : Int}
      (run : SourceOfflineDsuFindRun lp v before rv middle) (tail : DryEffects middle after) : DryEffects before after

private theorem effects_trans {a b c : OwnedHeap} (first : DryEffects a b) (second : DryEffects b c) : DryEffects a c := by
  induction first with
  | done => exact second
  | allocate run tail ih => exact .allocate run (ih second)
  | set run tail ih => exact .set run (ih second)
  | find run tail ih => exact .find run (ih second)

private theorem pop_effects {before after : OwnedHeap} {work : Nat} {v : Int}
    (run : SourceLnfSetPopRun work before v after) : DryEffects before after := by
  cases run with
  | pop remove => exact .set remove (.done _)

private theorem scan_effects {layout : UfDryRunLayout} {work : Nat} {rv : Int} {nodes : List Int} {before after : OwnedHeap}
    (run : SourceUfDryPredScanRun layout work rv nodes before after) : DryEffects before after := by
  induction run with
  | done => exact .done _
  | self same tail ih => exact ih
  | back different tree intervals guard tail ih => exact ih
  | add different tree intervals guard call tail ih => exact .set call ih

private theorem loop_effects {layout : UfDryRunLayout} {head : Int} {body work : Nat} {before after : OwnedHeap} {result : UfDryRunOutcome}
    (run : SourceUfDryLoopRun layout head body work before after result) : DryEffects before after := by
  induction run with
  | done => exact .done _
  | skip length positive pop lpRead find guard tail ih =>
    exact effects_trans (pop_effects pop) (.find find ih)
  | foreign length positive pop lpRead find guard foreign =>
    exact effects_trans (pop_effects pop) (.find find (.done _))
  | escape length positive pop lpRead find guard foreign intervals ancestor =>
    exact effects_trans (pop_effects pop) (.find find (.done _))
  | advance length positive pop lpRead find guard foreign intervals ancestor add predRead rowRead enumerate scan tail ih =>
    exact effects_trans (pop_effects pop) (.find find (.set add (effects_trans (scan_effects scan) ih)))

private theorem run_effects {layout : UfDryRunLayout} {head : Int} {seeds body : Nat} {before after : OwnedHeap} {result : UfDryRunOutcome}
    (run : SourceUfDryRunExtendRun layout head seeds before after result body) : DryEffects before after := by
  cases run with
  | run bodySet workSet loop =>
    cases workSet with
    | copy read unique enumeration allocate => exact .allocate bodySet (.allocate allocate (loop_effects loop))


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
  | @set before after middle method receiver value run tail ih =>
    have currentLive := sourceLnfEffectHistory_live live (sourceLnfNativeSet_effectHistory run)
    have currentRegistry : TreeFieldRegistry ⟨middle,before.owners⟩ tree := by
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
