import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceUfDryCallRestoreRows.lean').read_text()
helpers=old.split('private theorem dryCall_dictionaryFrame',1)[1].split('theorem sourceUfDryCall_restorePrefix_savedRowFrames',1)[0]
helpers='private theorem dryCall_dictionaryFrame'+helpers
start=old.index('theorem sourceUfDryCall_restorePrefix_savedRowFrames')
end=old.index('theorem sourceUfDryCall_restorePrefix_childrenRestore')
roots=old[start:end]
def adapt(t):
 t=t.replace('sourceUfDryCall_restorePrefix_','sourceUfDryReject_restorePrefix_')
 t=t.replace('probed dryAfter after : OwnedHeap','probed dryAfter cleaned after : OwnedHeap')
 t=t.replace('    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple dryAfter after)', '''    {hadSucc hadPred : Bool}
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter cleaned)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple cleaned after)''')
 t=t.replace('dry prefixRun','dry cleanup prefixRun')
 return t
roots=adapt(roots)
roots=roots.replace('dryCall_dictionaryFrame','reject_dictionaryFrame').replace('dryCall_arrayFrame','reject_arrayFrame')
# All these calls end at the source dry run; extend them through actual cleanup.
roots=roots.replace(' typed) dry\n',' typed) dry cleanup\n').replace(' typed dry\n',' typed dry cleanup\n')
roots=roots.replace('contents.dfs.children.typed) dry\n','contents.dfs.children.typed) dry cleanup\n').replace('contents.dfs.intervals.typed) dry\n','contents.dfs.intervals.typed) dry cleanup\n')
wrappers='''private theorem reject_dictionaryFrame {before dryAfter cleaned : OwnedHeap} {layout : UfDryRunLayout}
    {x y : Int} {body : Nat} {result : UfDryRunOutcome} {address succ pred : Nat} {hadSucc hadPred : Bool}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (dry : SourceUfDryCallRun layout x y before dryAfter result body)
    (cleanup : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred dryAfter cleaned) :
    cleaned.heap address = before.heap address := by
  have first := dryCall_dictionaryFrame typed dry
  exact ((sourceUfRejectGraphCleanup_frames cleanup).2 _ _ (first.trans typed) trivial).trans first

private theorem reject_arrayFrame {before dryAfter cleaned : OwnedHeap} {layout : UfDryRunLayout}
    {x y : Int} {body : Nat} {result : UfDryRunOutcome} {address succ pred : Nat} {hadSucc hadPred : Bool}
    {values : List Value} (typed : before.heap address = some (.array values))
    (dry : SourceUfDryCallRun layout x y before dryAfter result body)
    (cleanup : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred dryAfter cleaned) :
    cleaned.heap address = before.heap address := by
  have first := dryCall_arrayFrame typed dry
  exact ((sourceUfRejectGraphCleanup_frames cleanup).2 _ _ (first.trans typed) trivial).trans first

'''
s='''import LNF.Reducible.SourceUfDryRejectPrefix

/-! Captured row references, source values and target dictionary types through
    actual graph cleanup BEFORE the restore prefix. Same native heaps, original
    aliases and source-selected runs; no future protected-content premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+helpers+wrappers+roots+'\nend LNF.Reducible.DfsD3\n'
(f/'SourceUfDryRejectRows.lean').write_text(s)
