import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
p=(f/'SourceUfDryCallRestorePrefix.lean').read_text();a=p.index('theorem sourceUfDryCall_restorePrefix_savedInputs');b=p.index(' :\n    UfInsertionSavedMemory',a)
sig=p[a:b]
s='''import LNF.Reducible.SourceUfDryCallRestorePrefix

/-! Raw saved row identities and value sources through the actual caller probe
    and restore prefix; complete original child/interval restore subphases. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem dryCall_dictionaryFrame {before after : OwnedHeap} {layout : UfDryRunLayout}
    {x y : Int} {body : Nat} {result : UfDryRunOutcome} {address : Nat}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfDryCallRun layout x y before after result body) : after.heap address = before.heap address := by
  cases run with
  | call dispatch argument callee =>
    have first := (allocateOwned_existingObjects argument) _ _ typed
    exact (sourceUfDryRunExtend_dictionaryFrame (first.trans typed) callee).1.trans first

private theorem dryCall_arrayFrame {before after : OwnedHeap} {layout : UfDryRunLayout}
    {x y : Int} {body : Nat} {result : UfDryRunOutcome} {address : Nat} {values : List Value}
    (typed : before.heap address = some (.array values))
    (run : SourceUfDryCallRun layout x y before after result body) : after.heap address = before.heap address := by
  cases run with
  | call dispatch argument callee =>
    have first := (allocateOwned_existingObjects argument) _ _ typed
    exact (sourceUfDryRunExtend_arrayFrame (first.trans typed) callee).1.trans first

'''
# Private actual prefix frame from existing registration and DFS source lemmas.
short=sig[:sig.index('    {body : Nat}')].replace('theorem sourceUfDryCall_restorePrefix_savedInputs','private theorem caller_snapshotFrame')
s+=short+''' :
    SnapshotPayloadFrame captured probed ∧
    CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors := by
  have history := sourceUfInsertionCapture_history storage capture
  have current := maintainedHistory_projection storage history
  have owners := maintainedHistory_oldOwners storage history
  have predStorage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse predecessors :=
    ⟨storage.core,predRegistry⟩
  have currentPred := (maintainedHistory_projection predStorage (sourceUfInsertionCapture_history predStorage capture)).graph
  have frame := sourceUfInsertionCapture_existingFrame capture
  have reg : MaintainedBackendStorage registered targets.tree targets.children targets.intervals targets.reverse successors ∧
      GraphCellRegistry registered predecessors ∧ SnapshotPayloadFrame captured registered := by
    cases registration with
    | register loop =>
      have actual := sourceUfRegisterNodesRun_frames current currentPred (owners _ _ parentOwned) (owners _ _ typeOwned)
        (owners _ _ selfOwned) parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet
        ((frame _ _ lpTyped).trans lpTyped) different (sourceUfInsertionCapture_forestRead lpTyped capture)
        (owners _ _ forestOwned) loop
      exact ⟨actual.1,actual.2.1,actual.2.2.2.2.1⟩
  have registeredStorage : CallerGraphStorage registered targets.tree targets.children targets.intervals targets.reverse successors predecessors :=
    ⟨reg.1.core,reg.1.graph,reg.2.1⟩
  have insertedStorage := sourceCallerEdgeRun_storage registeredStorage edge
  have actual := sourceCallerInsertionDfsRun_result insertedStorage dfs
  exact ⟨snapshotPayloadFrame_trans reg.2.2
    (snapshotPayloadFrame_trans (sourceCallerEdgeRun_snapshotFrame registeredStorage edge) actual.2.1),actual.1⟩

'''
args='storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs'
sel='''(∀ row, row ∈ rows →
        readSubscript captured.heap (.reference saved.%s) (.integer row.key) = some (.reference row.row) ∧
        readSubscript captured.heap (.reference saved.dfs.%s) (.integer row.key) = some (.reference row.source) ∧
        data.dfs.%s row.key = some row.values)'''
result='''    after.heap saved.childRows = captured.heap saved.childRows ∧
    after.heap saved.intervalRows = captured.heap saved.intervalRows ∧
    after.heap saved.dfs.children = captured.heap saved.dfs.children ∧
    after.heap saved.dfs.intervals = captured.heap saved.dfs.intervals ∧
    (∀ rows : List UfSavedRow, %s →
      ∀ row, row ∈ rows → after.heap row.source = captured.heap row.source) ∧
    (∀ rows : List UfSavedRow, %s →
      ∀ row, row ∈ rows → after.heap row.source = captured.heap row.source) ∧
    (∃ entries order, after.heap targets.children = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap targets.intervals = some (.dictionary entries order))'''%(sel%('childRows','children','children'),sel%('intervalRows','intervals','intervals'))
s+=sig.replace('sourceUfDryCall_restorePrefix_savedInputs','sourceUfDryCall_restorePrefix_savedRowFrames')+' :\n'+result+''' := by
  have caller := caller_snapshotFrame '''+args+'''
  have memory := sourceUfInsertionCapture_savedMemory storage capture
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have dictionary : ∀ address entries order,
      captured.heap address = some (.dictionary entries order) →
      captured.owners address = some (.privateStorage 30) → after.heap address = captured.heap address := by
    intro address entries order typed owned
    have first := (caller.1 _ _ owned (by simp [SnapshotPayloadRegion])).1
    have second := dryCall_dictionaryFrame (first.trans typed) dry
    exact (sourceUfRestorePrefix_dictionaryFrame (second.trans (first.trans typed)) prefixRun).trans (second.trans first)
  have array : ∀ address values key,
      captured.heap address = some (.array values) →
      captured.owners address = some (.privateStorage key) → SnapshotPayloadRegion (.privateStorage key) →
      after.heap address = captured.heap address := by
    intro address values key typed owned region
    have first := (caller.1 _ _ owned region).1
    have second := dryCall_arrayFrame (first.trans typed) dry
    exact (sourceUfRestorePrefix_arrayFrame (second.trans (first.trans typed)) prefixRun).trans (second.trans first)
  have childDictionary : after.heap saved.dfs.children = captured.heap saved.dfs.children := by
    have first := (caller.1 _ _ memory.dfs.childrenOwned (by simp [SnapshotPayloadRegion])).1
    have second := dryCall_dictionaryFrame (first.trans contents.dfs.children.typed) dry
    exact (sourceUfRestorePrefix_dictionaryFrame (second.trans (first.trans contents.dfs.children.typed)) prefixRun).trans (second.trans first)
  have intDictionary : after.heap saved.dfs.intervals = captured.heap saved.dfs.intervals := by
    have first := (caller.1 _ _ memory.dfs.intervalsOwned (by simp [SnapshotPayloadRegion])).1
    have second := dryCall_dictionaryFrame (first.trans contents.dfs.intervals.typed) dry
    exact (sourceUfRestorePrefix_dictionaryFrame (second.trans (first.trans contents.dfs.intervals.typed)) prefixRun).trans (second.trans first)
  refine ⟨dictionary _ _ _ contents.children memory.childRowsOwned,
    dictionary _ _ _ contents.intervals memory.intervalRowsOwned,childDictionary,intDictionary,?_,?_,?_,?_⟩
  · intro rows selection row member
    obtain ⟨cell,values,reference,owned,typed⟩ := memory.dfs.childCells.cells row.key (.reference row.source) (selection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact array _ _ 33 typed owned (by simp [SnapshotPayloadRegion])
  · intro rows selection row member
    obtain ⟨cell,values,reference,owned,typed⟩ := memory.dfs.intervalCells.cells row.key (.reference row.source) (selection row member).2.1
    have equal := Value.reference.inj reference
    subst cell
    exact array _ _ 34 typed owned (by simp [SnapshotPayloadRegion])
  · obtain ⟨address,entries,order,reference,typed,owned⟩ := caller.2.core.children.dictionary
    have equal := Value.reference.inj reference
    subst address
    have second := dryCall_dictionaryFrame typed dry
    exact ⟨entries,order,(sourceUfRestorePrefix_dictionaryFrame (second.trans typed) prefixRun).trans (second.trans typed)⟩
  · obtain ⟨clock⟩ := caller.2.core.clock
    have equal := Value.reference.inj clock.intervalReference
    have typed : probed.heap targets.intervals = some (.dictionary clock.intervalEntries clock.intervalOrder) := by
      simpa only [equal] using clock.intervalHeap
    have second := dryCall_dictionaryFrame typed dry
    exact ⟨clock.intervalEntries,clock.intervalOrder,
      (sourceUfRestorePrefix_dictionaryFrame (second.trans typed) prefixRun).trans (second.trans typed)⟩

'''
# Old row domain after current prefix, selections from actual capture.
s+=sig.replace('sourceUfDryCall_restorePrefix_savedInputs','sourceUfDryCall_restorePrefix_rowsDomain')+''' :
    (∀ rows : List UfSavedRow, '''+sel%('childRows','children','children')+''' →
      UfOriginalRowsReads before.heap rows ∧ UfSavedRowsContents after.heap rows ∧ UfSavedRowsSeparate rows) ∧
    (∀ rows : List UfSavedRow, '''+sel%('intervalRows','intervals','intervals')+''' →
      UfOriginalRowsReads before.heap rows ∧ UfSavedRowsContents after.heap rows ∧ UfSavedRowsSeparate rows) := by
  have frames := sourceUfDryCall_restorePrefix_savedRowFrames '''+args+''' dry prefixRun
  have original := sourceUfCapture_savedRowsDomain reads capture
  constructor
  · intro rows selection
    have capturedRows := original.1 rows selection
    exact ⟨capturedRows.1,fun row member => (frames.2.2.2.2.1 rows selection row member).trans
      (capturedRows.2.1 row member),capturedRows.2.2⟩
  · intro rows selection
    have capturedRows := original.2 rows selection
    exact ⟨capturedRows.1,fun row member => (frames.2.2.2.2.2.1 rows selection row member).trans
      (capturedRows.2.1 row member),capturedRows.2.2⟩

'''
for kind,field,payload,target,index,typedaccess in [('children','childRows','children','children','1','frames.2.2.2.2.2.2.1'),('intervals','intervalRows','intervals','intervals','2','frames.2.2.2.2.2.2.2')]:
 s+=sig.replace('sourceUfDryCall_restorePrefix_savedInputs','sourceUfDryCall_restorePrefix_'+kind+'Restore')+'''
    {rows : List UfSavedRow} {restored : OwnedHeap}
    (selection : '''+sel%(field,payload,payload)+''')
    (complete : ∀ key, data.'''+('childRefs' if kind=='children' else 'intervalRefs')+''' key ≠ none → key ∈ data.'''+('childOrder' if kind=='children' else 'intervalOrder')+''')
    (restore : SourceUfOldRowsRestoreRun targets.'''+target+' saved.'+field+' saved.dfs.'+payload+''' rows after restored) :
    restored.heap targets.'''+target+''' = before.heap targets.'''+target+''' ∧
    (∀ row, row ∈ rows → restored.heap row.row = before.heap row.row) ∧
    (∀ key address, data.'''+('childRefs' if kind=='children' else 'intervalRefs')+''' key = some (.reference address) → restored.heap address = before.heap address) := by
  have frames := sourceUfDryCall_restorePrefix_savedRowFrames '''+args+''' dry prefixRun
  have domains := sourceUfDryCall_restorePrefix_rowsDomain '''+args+''' dry prefixRun
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have currentRefs := (frames.'''+('1' if kind=='children' else '2.1')+''').trans contents.'''+target+'''
  obtain ⟨entries,order,typed⟩ := '''+typedaccess+'''
  have domain := domains.'''+index+''' rows selection
  have result := sourceUfInsertionRestore_oldRows currentRefs typed
    (sourceUfInsertionCapture_rowDictionariesSeparate reads capture).'''+index+''' complete
    domain.1 domain.2.2 domain.2.1 restore
  exact ⟨result.1.trans reads.'''+target+'''.symm,result.2⟩

'''
s+='end LNF.Reducible.DfsD3\n';(f/'SourceUfDryCallRestoreRows.lean').write_text(s)
