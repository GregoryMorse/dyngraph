import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
s='''import LNF.Reducible.SourceUfDryRunRestore

/-! Exact read-only insert_edge dispatch that reaches _dry_run_extend, including
    native immediate-header get/default and short-circuit cross-edge helpers.
    The actual {x} argument allocates before the callee's body/work sets. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def sourceUfSelfGet (heap : Heap) (self : Nat) (field : String) (key : Int) (fallback : Value) : Option Value := do
  let receiver ← readAttribute heap (.reference self) field
  match receiver with
  | .reference address =>
    match heap address with
    | some (.dictionary entries _) => return (entries key).getD fallback
    | _ => none
  | _ => none

def sourceUfCallerCrossEdge (heap : Heap) (intervals : Nat) (x y : Int) : Option Bool := do
  let back ← sourceCallerBackCross heap intervals x y
  if back then return true
  sourceCallerForwardCross heap intervals x y

inductive SourceUfDryDispatchRun (layout : UfDryRunLayout) (x y : Int) (heap : Heap) : Int → Prop where
  | back {parent : Value}
      (different : x ≠ y)
      (tree : readAttribute heap (.reference layout.self) "dfs_tree" = some (.reference layout.tree))
      (parentRead : sourceTreeParentRead heap (.reference layout.tree) (.integer y) = some parent)
      (nonTree : parent ≠ .integer x)
      (intervals : readAttribute heap (.reference layout.self) "dfs_int" = some (.reference layout.intervals))
      (back : sourceCallerBackEdge heap layout.tree layout.intervals x y = some true) :
      SourceUfDryDispatchRun layout x y heap y
  | cross {parent : Value} {hy : Int}
      (different : x ≠ y)
      (tree : readAttribute heap (.reference layout.self) "dfs_tree" = some (.reference layout.tree))
      (parentRead : sourceTreeParentRead heap (.reference layout.tree) (.integer y) = some parent)
      (nonTree : parent ≠ .integer x)
      (intervals : readAttribute heap (.reference layout.self) "dfs_int" = some (.reference layout.intervals))
      (back : sourceCallerBackEdge heap layout.tree layout.intervals x y = some false)
      (header : sourceUfSelfGet heap layout.self "loopParent" y (.integer 0) = some (.integer hy))
      (nonzero : hy ≠ 0)
      (established : sourceUfSelfGet heap layout.self "looptype" hy (.integer 0) = some (.integer 1))
      (ancestor : sourceCallerAncestor heap layout.intervals hy x = some true)
      (cross : sourceUfCallerCrossEdge heap layout.intervals x y = some true) :
      SourceUfDryDispatchRun layout x y heap hy

inductive SourceUfDryCallRun (layout : UfDryRunLayout) (x y : Int) (before : OwnedHeap) :
    OwnedHeap → UfDryRunOutcome → Nat → Prop where
  | call {head : Int} {seeds body : Nat} {seeded after : OwnedHeap} {result : UfDryRunOutcome}
      (dispatch : SourceUfDryDispatchRun layout x y before.heap head)
      (argument : allocateOwned before seeds (.privateStorage 57) (.set [.integer x]) = some seeded)
      (callee : SourceUfDryRunExtendRun layout head seeds seeded after result body) :
      SourceUfDryCallRun layout x y before after result body

private theorem seed_savedInputs {before after : OwnedHeap} {seeds : Nat} {x : Int}
    {saved : UfInsertionSaved} {data : UfInsertionPayload} {links : List UfSavedLink} {tupleValues : List Value}
    (live : StorageLive before) (memory : UfInsertionSavedMemory before saved)
    (outer : UfInsertionOuterSavedMemory before saved links)
    (contents : UfInsertionPayloadContents before.heap saved data)
    (tupleOwner : before.owners saved.dfsTuple = some (.privateStorage 32))
    (tuple : before.heap saved.tuple = some (.array tupleValues))
    (list : before.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))))
    (rows : UfSavedLinksContents before.heap links)
    (argument : allocateOwned before seeds (.privateStorage 57) (.set [.integer x]) = some after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array tupleValues) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have frame := allocateOwned_existingObjects argument
  have owners : ∀ address role, before.owners address = some role → after.owners address = some role := by
    intro address role owned
    exact (allocateOwned_old_frame live owned argument).2.trans owned
  have finalOuter : UfInsertionOuterSavedMemory after saved links :=
    ⟨owners _ _ outer.forest,owners _ _ outer.linksOwned,(fun link member => owners _ _ (outer.rows link member)),
      owners _ _ outer.parents,owners _ _ outer.types,owners _ _ outer.counts,owners _ _ outer.tuple⟩
  have finalContents : UfInsertionPayloadContents after.heap saved data :=
    ⟨ufDfsSnapshotContents_frame contents.dfs frame,(frame _ _ contents.dfsTuple).trans contents.dfsTuple,
      (frame _ _ contents.children).trans contents.children,(frame _ _ contents.intervals).trans contents.intervals,
      (frame _ _ contents.forest).trans contents.forest,(frame _ _ contents.parents).trans contents.parents,
      (frame _ _ contents.types).trans contents.types,(frame _ _ contents.counts).trans contents.counts⟩
  exact ⟨ufInsertionSavedMemory_payloadFrame memory (snapshotPayloadFrame_allocate live argument),
    finalOuter,finalContents,owners _ _ tupleOwner,(frame _ _ tuple).trans tuple,(frame _ _ list).trans list,
    fun link member => (frame _ _ (rows link member)).trans (rows link member)⟩

theorem sourceUfDryCall_savedInputs {before after : OwnedHeap} {layout : UfDryRunLayout} {x y : Int}
    {body : Nat} {result : UfDryRunOutcome} {saved : UfInsertionSaved} {data : UfInsertionPayload}
    {links : List UfSavedLink} {tupleValues : List Value}
    (live : StorageLive before) (memory : UfInsertionSavedMemory before saved)
    (outer : UfInsertionOuterSavedMemory before saved links)
    (contents : UfInsertionPayloadContents before.heap saved data)
    (tupleOwner : before.owners saved.dfsTuple = some (.privateStorage 32))
    (tuple : before.heap saved.tuple = some (.array tupleValues))
    (list : before.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))))
    (rows : UfSavedLinksContents before.heap links)
    (call : SourceUfDryCallRun layout x y before after result body) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array tupleValues) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  cases call with
  | call dispatch argument callee =>
    have seeded := seed_savedInputs live memory outer contents tupleOwner tuple list rows argument
    have result := sourceUfDryRunExtend_savedInputs seeded.1 seeded.2.1 seeded.2.2.1 seeded.2.2.2.1
      seeded.2.2.2.2.1 seeded.2.2.2.2.2.1 seeded.2.2.2.2.2.2 callee
    exact ⟨result.1,result.2.1,result.2.2.1,result.2.2.2.1,result.2.2.2.2.1.trans seeded.2.2.2.2.1,result.2.2.2.2.2⟩

'''
prev=(f/'SourceUfDryRunExtend.lean').read_text();a=prev.index('theorem sourceUfCaller_registrationDfsDryRun_savedInputs');b=prev.index('end LNF.Reducible.DfsD3',a)
part=prev[a:b].replace('sourceUfCaller_registrationDfsDryRun_savedInputs','sourceUfCaller_registrationDfsDryCall_savedInputs')
part=part.replace('    {head : Int} {seeds body : Nat} {result : UfDryRunOutcome}','    {body : Nat} {result : UfDryRunOutcome}')
part=part.replace('SourceUfDryRunExtendRun ⟨self,targets.tree,targets.intervals⟩ head seeds probed after result body','SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed after result body')
a=part.index('  have result := sourceUfDryRunExtend_savedInputs')
part=part[:a]+'''  exact sourceUfDryCall_savedInputs initialData.2.2.2.2.2.2.2.core.live
    initialData.1 initialData.2.1 initialData.2.2.1 initialData.2.2.2.1
    initialData.2.2.2.2.1 initialData.2.2.2.2.2.1 initialData.2.2.2.2.2.2.1 dry

'''
s+=part
# Compose the source-selected call all the way into the forest/link restore subphase.
prev=(f/'SourceUfDryRunRestore.lean').read_text();a=prev.index('theorem sourceUfDryRunExtend_restore_forest');b=prev.index('end LNF.Reducible.DfsD3',a)
part=prev[a:b].replace('sourceUfDryRunExtend_restore_forest','sourceUfDryCall_restore_forest').replace('sourceUfCaller_registrationDfsDryRun_savedInputs','sourceUfCaller_registrationDfsDryCall_savedInputs')
part=part.replace('    {head : Int} {seeds body : Nat} {result : UfDryRunOutcome}','    {body : Nat} {result : UfDryRunOutcome}')
part=part.replace('SourceUfDryRunExtendRun ⟨self,targets.tree,targets.intervals⟩ head seeds probed changed result body','SourceUfDryCallRun ⟨self,targets.tree,targets.intervals⟩ x y probed changed result body')
s+=part+'\nend LNF.Reducible.DfsD3\n'
(f/'SourceUfDryCall.lean').write_text(s)
