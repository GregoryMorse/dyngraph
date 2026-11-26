import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
old=(f/'SourceUfAddNodeOperationsRestore.lean').read_text()
caller=(f/'SourceUfCallerRegistration.lean').read_text()
a=caller.index('theorem sourceUfCaller_registrationProbeSavedMemory');b=caller.index(' :\n    UfInsertionSavedMemory after saved',a)
signature=caller[a:b].replace('sourceUfCaller_registrationProbeSavedMemory','sourceUfCaller_registrationOperations_savedForest').replace('{before captured after : OwnedHeap}','{before captured registered : OwnedHeap}').replace('x y captured after','x y captured registered')
start=old.index('    {changed restored after : OwnedHeap}')
end=old.index(' := by',start)
rest=old[start:end]
proof=old[end:old.index('\nend LNF.',end)]
a=proof.index('  have savedData :=');b=proof.index('  have currentForest',a)
proof=proof[:a]+'''  have result := sourceUfCaller_registrationProbeSavedMemory storage predRegistry parentOwned typeOwned selfOwned
    parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different
    forestOwned reads items capture registration
  have linkData := sourceUfInsertionCapture_links reads.forest items capture
  have savedData : registered.heap saved.forestValues = some (.dictionary data.forest data.forestOrder) ∧
      registered.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
      UfSavedLinksContents registered.heap links ∧ UfCapturedLinksReads before.heap links ∧
      UfCapturedForestRefs before.heap targets.forest links ∧ links.map UfSavedLink.key = data.forestOrder :=
    ⟨result.2.1.forest,result.2.2.2.1,result.2.2.2.2.1,linkData.1,linkData.2.2.2.1,linkData.2.2.2.2⟩
''' +proof[b:]
# savedData is no longer headed by saved-memory field.
proof=proof.replace('savedData.2.2.2.2.2.1','savedData.2.2.2.2.1').replace('savedData.2.2.2.2.2.2','savedData.2.2.2.2.2')
proof=proof.replace('savedData.2.2.2.2.1','savedData.2.2.2.1') if False else proof
# Replace individual projections using a temporary token map (avoid cascading replacements).
mapping={'savedData.2.1':'savedData.1','savedData.2.2.1':'savedData.2.1','savedData.2.2.2.1':'savedData.2.2.1','savedData.2.2.2.2.1':'savedData.2.2.2.1','savedData.2.2.2.2.2.1':'savedData.2.2.2.2.1','savedData.2.2.2.2.2.2':'savedData.2.2.2.2.2'}
# Rebuild from original tail so all projection replacements are simultaneous.
import re
prefix=proof[:proof.index('  have currentForest')]
tail=old[old.index('  have currentForest'):old.index('\nend LNF.')]
tail=re.sub(r'savedData(?:\.\d)+',lambda m:mapping[m.group()],tail)
proof=prefix+tail
header='''import LNF.Reducible.SourceUfCallerRegistration
import LNF.Reducible.SourceUfAddNodeOperationsRestore

/-! Selected complete registration followed by actual UF operations. Saved native
    payload and forest/link restore inputs are derived from original capture;
    this is not yet the DFS/sweep/full-helper rejection theorem. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem dictionaryLists_operations {before after : OwnedHeap} {address : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists before.heap address data order)
    (run : SourceUfOperationsRun before after) : SnapshotDictionaryLists after.heap address data order := by
  apply snapshotDictionaryLists_ofRaw
    ((sourceUfOperations_dictionaryFrame view.typed run).trans view.typed) view.absent
  intro key value read
  obtain ⟨cell,values,reference,typed,actual⟩ := view.cells key value read
  exact ⟨cell,values,reference,(sourceUfOperations_arrayFrame typed run).trans typed,actual⟩

theorem sourceUfOperations_payloadContents {before after : OwnedHeap} {saved : UfInsertionSaved} {data : UfInsertionPayload}
    (contents : UfInsertionPayloadContents before.heap saved data)
    (run : SourceUfOperationsRun before after) : UfInsertionPayloadContents after.heap saved data := by
  have level : SnapshotLevelContents after.heap saved.dfs.level data.dfs.level := by
    cases typed : data.dfs.level with
    | none => simpa only [SnapshotLevelContents,typed] using contents.dfs.level
    | some value =>
      obtain ⟨address,reference,heap⟩ := (show ∃ address, saved.dfs.level = .reference address ∧
        before.heap address = some (.dictionary value.1 value.2) from by
          simpa only [SnapshotLevelContents,typed] using contents.dfs.level)
      exact ⟨address,reference,(sourceUfOperations_dictionaryFrame heap run).trans heap⟩
  exact ⟨⟨dictionaryLists_operations contents.dfs.children run,
      (sourceUfOperations_dictionaryFrame contents.dfs.parents run).trans contents.dfs.parents,
      (sourceUfOperations_arrayFrame contents.dfs.roots run).trans contents.dfs.roots,
      level,dictionaryLists_operations contents.dfs.intervals run,
      (sourceUfOperations_dictionaryFrame contents.dfs.reverse run).trans contents.dfs.reverse⟩,
    (sourceUfOperations_arrayFrame contents.dfsTuple run).trans contents.dfsTuple,
    (sourceUfOperations_dictionaryFrame contents.children run).trans contents.children,
    (sourceUfOperations_dictionaryFrame contents.intervals run).trans contents.intervals,
    (sourceUfOperations_dictionaryFrame contents.forest run).trans contents.forest,
    (sourceUfOperations_dictionaryFrame contents.parents run).trans contents.parents,
    (sourceUfOperations_dictionaryFrame contents.types run).trans contents.types,
    (sourceUfOperations_arrayFrame contents.counts run).trans contents.counts⟩

'''
(f/'SourceUfCallerRegistrationRestore.lean').write_text(header+signature+'\n'+rest+proof+'\nend LNF.Reducible.DfsD3\n')
